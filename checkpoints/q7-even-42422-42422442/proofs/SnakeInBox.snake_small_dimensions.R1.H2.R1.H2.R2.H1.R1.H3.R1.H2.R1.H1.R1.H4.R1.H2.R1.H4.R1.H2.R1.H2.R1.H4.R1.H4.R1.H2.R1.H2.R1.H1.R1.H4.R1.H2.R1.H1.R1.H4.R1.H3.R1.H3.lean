import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s38520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 8707755005684329529380) (lf 57349)) (node (lf 10846928735012479320070) (lf 1008901984982138926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1548461) (lf 963875884648546368) (lf 1548461) (lf 1548461)) (node (lf 15101321431) (lf 1130534361507938372) (lf 15101321431) (lf 15101321431))) (node (node (lf 13356032135) (lf 3359035) (lf 8707746009480191049784) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 1008922877850550356) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 7379562416274619760686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 7231952413996934955016) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174434898054) (lf 3285391) (lf 8781713156148537688168) (lf 79174434898054)) (node (lf 106114751766673) (lf 7896071233846752313360) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 7896161338824648720460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630382) (lf 9002749776382260445198) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118209782145171) (lf 98966985670680) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 1008906378532012056) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 1130531059751780372) (lf 14832804037) (lf 14832804037)) (node (lf 17249001705) (lf 8707610882799672016918) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597575) (lf 3195149) (lf 6789194543922755797030) (lf 1597575)) (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 1135024765116842070) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 140754334384208) (lf 843843) (lf 843843))) (node (node (lf 900799099506311300) (lf 3211591) (lf 8707755023276515573828) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 783705503086870544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 7896026217641687826484) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 8560226073697495678984) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3288473613) (lf 3342711) (lf 3288473613) (lf 3288473613)) (node (lf 16308953267) (lf 9298122862643030704144) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1153035863346249742) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 123151745310744) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 954875276826345496) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038103) (lf 1130537656955863062) (lf 14967038103) (lf 14967038103)) (node (lf 2056315) (lf 1153022669743390742) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 7674674293757002055728) (lf 4630683653)) (node (lf 101716168319113) (lf 954868679756505152) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151792) (lf 9371756731943835041836) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 140754334679156) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3375445) (lf 9076861041537218084932) (lf 42334217707533)) (node (lf 97318524510375) (lf 1008898685172187152) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 7896107283534492270646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 6051171644292049518604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 936828446616682632) (lf 3506559) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573477) (lf 139649252048920) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 1130500272888872972) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549861) (lf 7231952420594004721684) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362280977) (lf 109964250382408) (lf 4362280977) (lf 4362280977)) (node (lf 864792845495992488) (lf 918828893258481708) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761931) (lf 1130511269750145062) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 8707908120375079010326) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 8781587024572645507120) (lf 4764803079)) (node (lf 3154468875) (lf 963880284506996808) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172896167502018) (lf 7896161321232462676012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 7231799291609604079624) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758505101) (lf 3318163) (lf 8781713137456840015942) (lf 13758505101)) (node (lf 35737416622125) (lf 9297942718657935556624) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 8265060184905422045248) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 1153052355886694412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182981059645284720658) (lf 900827137522073616) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 31339772796967) (lf 918829986595848216) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1130511268139532302) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 9003074038853966594068) (lf 16577880279) (lf 16577880279))) (node (node (lf 10773348923200854310916) (lf 864785690951942188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 2056363) (lf 900818892795478068) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1130537658700693552) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 8707655926492527198244) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8560226089090658467876) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1144021519413788718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 954873083440300104) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297))) (node (node (lf 79791760533807327459983364) (lf 3522875) (lf 8707755016679445807160) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 1135024762163740739) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 9371810776238875213870) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3482023) (lf 9076870070726705397868) (lf 95667109314694)) (node (lf 797232803100295312) (lf 7896107262643771342864) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854109071898083468) (lf 9298167931624653324364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976881) (lf 1153012773601722382) (lf 7449976881) (lf 7449976881))) (node (node (lf 117659959222418) (lf 105557613084696) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642742935) (lf 918839882200645656) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416725) (lf 1130538756333289492) (lf 16443416725) (lf 16443416725)) (node (lf 16577798329) (lf 7305703369191469744150) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335443) (lf 3195157) (lf 8707691956389057855526) (lf 1335443)) (node (lf 101716168335525) (lf 963877534855512118) (lf 101716168335525) (lf 101716168335525)) (node (lf 1581121) (lf 1144052855092527228) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130538761970434152) (lf 1925349) (lf 1925349))) (node (node (lf 900812294115631236) (lf 3457353) (lf 1153030369411907652) (lf 900812294115631236)) (node (lf 8707709976289488437388) (lf 900799095143333904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 7896071253637961613364) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 9076734907762302648328) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 3375485) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 9372080975723843518480) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 1130512367248523272) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 9076861011850404134926) (lf 16443662547) (lf 16443662547))) (node (node (lf 14765162636) (lf 138546787147800) (lf 14765162636) (lf 14765162636)) (node (lf 1405158271937331224) (lf 1144026463994478616) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116066455) (lf 1130500274499485732) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007723) (lf 8707745990788493377558) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 7305793455477668479024) (lf 11074084997)) (node (lf 128105521225897) (lf 963877535526600768) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 8781289765007005958152) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 1153056757691367492) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 7379472327789397770256) (lf 131403519221927) (lf 131403519221927)) (node (lf 876619) (lf 9371864823832450269238) (lf 876619) (lf 876619)) (node (lf 68726792233005) (lf 7674584201973245181964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 107212047581200) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 864785690750451736) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912656949392) (lf 1130517865075179532) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443416757) (lf 1153022669609173012) (lf 16443416757) (lf 16443416757))) (node (node (lf 303139) (lf 116561320149076) (lf 303139) (lf 303139)) (node (lf 516139) (lf 1135001675372658732) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130533259983028262) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 9076861016248450646038) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 8707908134668730171440) (lf 2617434119)) (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 9371909854331165917228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8707538817509052563464) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758734477) (lf 3490145) (lf 1153055658313941062) (lf 13758734477)) (node (lf 4362477613) (lf 7527082309176361648144) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 9298113881832055013440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1040495) (lf 7674521152677973508110) (lf 1040495) (lf 1040495))) (node (node (lf 14295408787) (lf 1008895936393117712) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 1135002771930857496) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 1130533258372415502) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783927) (lf 1153055654958497812) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905692598437) (lf 918841537910636588) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575917) (lf 1008905283852566580) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130512370469748792) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 1153018272636338212) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 9076734923155465437220) (lf 1106053)) (node (lf 100616656707719) (lf 900827139937992756) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 1144024267790205000) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 1130537660177088582) (lf 15101305041) (lf 15101305041))) (node (node (lf 9740205143287027277828) (lf 3522881) (lf 1153035866164822072) (lf 9740205143287027277828)) (node (lf 103915728511141) (lf 1135030264486920288) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 8265060175009817395246) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3228021) (lf 1153056760375722092) (lf 26939175854093)) (node (lf 1466419) (lf 8265060158517142978576) (lf 1466419) (lf 1466419)) (node (lf 7449747471) (lf 9298167936022699835476) (lf 7449747471) (lf 7449747471)) (node (lf 7315726417) (lf 8707691943194918322190) (lf 7315726417) (lf 7315726417))) (node (node (lf 1677910037) (lf 112155286855704) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 1135012667535654936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 8781442895090918227990) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 872488965) (lf 3326231) (lf 8707800042780114944038) (lf 872488965)) (node (lf 97318121824393) (lf 1135007169977540662) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691389105) (lf 9371729710346070769708) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1108015258960576620) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3457357) (lf 9002947964452679057476) (lf 11476770955)) (node (lf 61026184060967) (lf 1008885487810838544) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 9298077846437966217268) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9076842994153359736840) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 3473789) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 100066832859160) (lf 31339638464533) (lf 31339638464533)) (node (lf 794705) (lf 1130534357481406472) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 7674521155976508391444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188431) (lf 94569274638371) (lf 188431) (lf 188431)) (node (lf 12416639157) (lf 1135024762163740696) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 936838890701586468) (lf 15101255881) (lf 15101255881)) (node (lf 2056427) (lf 8707754997987748134934) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 8781532981377116962864) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 1008913531800387648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3490135) (lf 9002947965552190685254) (lf 112709673787531)) (node (lf 131403384938639) (lf 9297933711458680799248) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 9371954895824997842998) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 7674737324360576057356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 963864884028997656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130538755796418572) (lf 1728595) (lf 1728595)) (node (lf 69826975260759) (lf 8707745989688981749780) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351843) (lf 123158389915744) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 918829992770109486) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (node (lf 1720444884832075838) (lf 7305658340891777351716) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 9003074054247129382960) (lf 10134560903)) (node (lf 1417261) (lf 1008918473160097859) (lf 1417261) (lf 1417261)) (node (lf 6912925767) (lf 8264952088618760306734) (lf 6912925767) (lf 6912925767)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167))) (node (node (lf 139279) (lf 3309923) (lf 9003056057440805912656) (lf 139279)) (node (lf 97318524526761) (lf 7379517363785671557136) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886871693) (lf 9298167925027583557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 6493992582353198022670) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087049461892) (lf 1134986279256612880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 900818886352863256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 1130485979774369812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805995245751) (lf 7231862349700968775702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 1135001675037114412) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 954863187835650102) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1130534360702631992) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 8707691955289546227748) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 8781713118765142343716) (lf 1597573)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 1135019267558703180) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1130533262801600592) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3227973) (lf 9076861034940148318264) (lf 92918464454789)) (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101424440460528091144) (lf 9298167915131978907694) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3162487) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 8265096187314162008080) (lf 12282405043) (lf 12282405043)) (node (lf 1504262754050588742) (lf 1130481580922486792) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657385143260479568) (lf 8707754993589701623822) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3825410071) (lf 116561319460888) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 963880277192015896) (lf 1515577) (lf 1515577)) (node (lf 1540295949585891350) (lf 1130517865746268182) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17248886969) (lf 7305739397988488773654) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1153051258119880742) (lf 1409392645)) (node (lf 128104447402121) (lf 918839888039215168) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695665) (lf 7527082324569524437036) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 1130537662861443182) (lf 1990891) (lf 1990891))) (node (node (lf 909820592747806859) (lf 3408207) (lf 9003056050843736145988) (lf 909820592747806859)) (node (lf 34637770711055) (lf 819747500822282256) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638077641) (lf 9371954894725486215220) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 1153051256106614792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 116559507521560) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 1130481581190922252) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 6493992585651732906004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 794649) (lf 98967322124340) (lf 794649) (lf 794649)) (node (lf 106115288703145) (lf 1144052852273938456) (lf 106115288703145) (lf 106115288703145)) (node (lf 1745097) (lf 1130538757407031332) (lf 1745097) (lf 1745097)) (node (lf 14020088513050675216444) (lf 8707800033984021921814) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3440941) (lf 8707755012281399296048) (lf 1105927)) (node (lf 8560118009301034107016) (lf 1144019869408149568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8707529810309797806088) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731940485) (lf 3440987) (lf 8781695123058330501190) (lf 9731940485)) (node (lf 8781505959783715651726) (lf 7379481334988652527632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 8265042170506912530496) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598572) (lf 8707908114877520871436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 945853788350218387) (lf 864780748316999696) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002839869819446395028) (lf 810743593928343576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 738668412469018638) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 1153030366190682132) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 1135002774884286510) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1130517867491098672) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 7231916400593078714404) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 1153052358302613552) (lf 11208351879)) (node (lf 59926672416805) (lf 1135019269370642508) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 7527091332868290822190) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 7674638242969750470664) (lf 7449927751) (lf 7449927751))) (node (node (lf 385039) (lf 3260777) (lf 9003074071839315427408) (lf 385039)) (node (lf 97318524493969) (lf 8264961079325340647440) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306155323533) (lf 9298077857433082495048) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663206) (lf 7674584203072756809742) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832447000599) (lf 11275624472) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 1144013269854748696) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 1130504671472320532) (lf 14295916741) (lf 14295916741)) (node (lf 17249001717) (lf 8707601875600417259542) (lf 17249001717) (lf 17249001717))) (node (node (lf 8412490009117514285188) (lf 819750800632234030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 1144014372185554998) (lf 16980123837) (lf 16980123837)) (node (lf 1810645) (lf 1130512371275055172) (lf 1810645) (lf 1810645)) (node (lf 1157564759124213952) (lf 8560172045895129923620) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8781541981979301953572) (lf 155653)) (node (lf 10847144912193109418018) (lf 1008913530592428078) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16980091053) (lf 1008911880922333248) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1130537660042870852) (lf 17114603743) (lf 17114603743))) (node (node (lf 1122313) (lf 3391803) (lf 1153029269094957112) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 1144030862041055299) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 7896071250339426730030) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 7305739390291907379208) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 3375473) (lf 9076861061328427384936) (lf 783705509597364358)) (node (lf 106114751733905) (lf 8265006115321614434320) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707800064226900869260) (lf 8265096220299510841420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 9076536752677232869390) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145159) (lf 100066497314840) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 1135007169977434136) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803989) (lf 1130533258775068692) (lf 14832803989) (lf 14832803989)) (node (lf 2105591) (lf 1153012774138593302) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3244301) (lf 7674638259462424887334) (lf 1204363)) (node (lf 8486322021408760414342) (lf 900827140072210486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 1144031964371599446) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 1130533264412213352) (lf 942147) (lf 942147))) (node (node (lf 7379454313395251101828) (lf 3260743) (lf 8781541999571487998020) (lf 7379454313395251101828)) (node (lf 8707655931444491223180) (lf 810727101253746704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 8264961099116549947444) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 8707800026287440527368) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 16308920467) (lf 9371909838938003128336) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1130500272620437512) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 8707908115977032499214) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410057) (lf 123158389325848) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710617616408) (lf 963882476215304216) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16577650887) (lf 1130538756467507222) (lf 16577650887) (lf 16577650887)) (node (lf 1024123) (lf 7305793441184017317910) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 8707691961886615994416) (lf 4630814725)) (node (lf 128105521160357) (lf 954870336271843392) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231119024) (lf 7084369473998944649260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 140754334695542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217674757) (lf 3391829) (lf 1153051260133146692) (lf 42334217674757)) (node (lf 97318524510351) (lf 6420241635954756255760) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 8265042165009354391606) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 936845489248256140) (lf 3539327) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322573461) (lf 783720896249823256) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 1130504670935449612) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549845) (lf 7305739396888977145876) (lf 16980549845) (lf 16980549845))) (node (node (lf 6509764625) (lf 112161460944931) (lf 6509764625) (lf 6509764625)) (node (lf 516157) (lf 954857690277511212) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1130512369261789222) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 8781695096670051434518) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 9002947953457562779696) (lf 1543626759)) (node (lf 7181000715) (lf 1008916280780783688) (lf 7181000715) (lf 7181000715)) (node (lf 7822338331541218279556) (lf 8265096202707324796972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7305586267904576503816) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3375457) (lf 9076861042636729712710) (lf 112711552868493)) (node (lf 3288719405) (lf 9371729694952907980816) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 9298077853035035983936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 6051198666989325418510) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 918823943845543952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508531) (lf 954858784151683096) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135158341) (lf 1130512367651176462) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 9076861015148939018260) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348927598900822020) (lf 878307491996762156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1126004373065187498) (lf 918833291304992820) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 1130538758212337712) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 8781442902787499622436) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 8707800041680603316260) (lf 548875)) (node (lf 100617059377319) (lf 819754099167117364) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 963880282695057480) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 1130531063107223622) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 1153030368606601272) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 1144031961552699459) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874311) (lf 7527172397661583638574) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8781478916191355863048) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3424627) (lf 1153052362329145452) (lf 1187857)) (node (lf 864788446912544912) (lf 8265042144118633463824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436432455) (lf 9371954907919625748556) (lf 5436432455) (lf 5436432455)) (node (lf 7449944145) (lf 8781442890692871716878) (lf 7449944145) (lf 7449944145))) (node (node (lf 963870385950048390) (lf 107215269134360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 954868679756480536) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 140754333892628) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023609) (lf 7674638250666331865110) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1597587) (lf 3277077) (lf 7305793449980110340134) (lf 1597587)) (node (lf 92919941079177) (lf 1008906383028650038) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362575929) (lf 7084333445201925619756) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 140754334580840) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3375437) (lf 8560226106682844512324) (lf 1138699)) (node (lf 1433647) (lf 918813493921251344) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 8265006135112823734324) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864371) (lf 94569274638360) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 1130517864806744072) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1153051256509267982) (lf 16443662515) (lf 16443662515))) (node (node (lf 14765490324) (lf 138551552344088) (lf 14765490324) (lf 14765490324)) (node (lf 1405158271937314840) (lf 1008922871206674456) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9076798001593970114710) (lf 1130504672546062372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1153029266813255702) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 7674728336952530599984) (lf 13221568645)) (node (lf 128104984289417) (lf 1008911876090232867) (lf 128104984289417) (lf 128104984289417)) (node (lf 614467) (lf 7379562415175108132908) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1152999579059339272) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270329483268) (lf 3408215) (lf 8560226107782356140102) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 7527046280379342618640) (lf 105015240155279) (lf 105015240155279)) (node (lf 614411) (lf 8265105215404137693238) (lf 614411) (lf 614411)) (node (lf 139104127639757) (lf 7674638245168773726220) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 92369916657680) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 900814488306286616) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734800) (lf 1130531059214909452) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664461493) (lf 7305793440084505690132) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 117659019796566) (lf 319523) (lf 319523)) (node (lf 417835) (lf 819750800967778350) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 1130534359494672422) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1153051257046138902) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 8781695110963702595632) (lf 4764917767)) (node (lf 11745452171) (lf 954875276826345539) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8781325793804024987656) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 1153056757825585222) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 7896017190651223769104) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082885) (lf 8265105220901695832128) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 8781325797102559870990) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147925125) (lf 1008885487811190800) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508503) (lf 1144009971319816216) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045589) (lf 1130534357884059662) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 6125057705276382412822) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517145063557) (lf 1008900885470511148) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389140541) (lf 864791195288076342) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 1130517868027969592) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 7231952429390097743908) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1153035864822644772) (lf 1138821)) (node (lf 127005875314855) (lf 954870335466537012) (lf 127005875314855) (lf 127005875314855)) (node (lf 516151) (lf 954875282463555660) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 1130538759688732742) (lf 17248821469) (lf 17248821469))) (node (node (lf 92918464454791) (lf 3547567) (lf 8707908139066776682552) (lf 92918464454791)) (node (lf 97318390243469) (lf 1144037461594194016) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 9371864819434403758126) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 9002893888271801679880) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 3277173) (lf 1140973577) (lf 1140973577)) (node (lf 3691421747) (lf 9298077826646756917264) (lf 3691421747) (lf 3691421747)) (node (lf 7449698375) (lf 9371954912317672259668) (lf 7449698375) (lf 7449698375)) (node (lf 7315726385) (lf 8707745986390446866446) (lf 7315726385) (lf 7315726385))) (node (node (lf 13745439023113) (lf 112163272884248) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 1144019866924613656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130504671606538262) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007273) (lf 9076590800270807924758) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 128104984289447) (lf 1144014371850010678) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 6715425585324827770924) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 1130538762238869612) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3490125) (lf 9076734940747651481668) (lf 13624254603)) (node (lf 61026184060943) (lf 1134986279256260624) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012101) (lf 7896161325630509187124) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 1153049057083326472) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 3506557) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 105564391079960) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 1130537656016338952) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 8707538824106122330132) (lf 2007157) (lf 2007157))) (node (node (lf 157234323701774) (lf 94569275613228) (lf 157234323701774) (lf 157234323701774)) (node (lf 106115288719529) (lf 1144031961552699416) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843415) (lf 1130517866685792292) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 8781541974282720559126) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 1153029268558086192) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 1135012670153392192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 7305577260705321746440) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988683) (lf 3539287) (lf 9076734941847163109446) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 6641611572038928285712) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 7527172407557188288576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 878297594512916496) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1008900880973791256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 140754333827084) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 7674737328758622568468) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368227) (lf 138549740724348) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 954858789789138990) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130504673351368752) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529086) (lf 7674593222366639472676) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 9076861030542101807152) (lf 11208302727)) (node (lf 26941055131661) (lf 1008918479804039244) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839052807) (lf 9371756733043346669614) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 7305658325498614562824) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3342691) (lf 9076843033735778336848) (lf 3154255887)) (node (lf 106114751783085) (lf 7527091316375616405520) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 9371954901322555981888) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 6789140487533087719438) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 1144003925214478352) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 918833285130780696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509879316) (lf 1130493676355878932) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323415) (lf 7305649325995941199894) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 1135014320024813612) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 963870387090407478) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 1130537659237564472) (lf 1843421) (lf 1843421)) (node (lf 17249050817) (lf 9076626836764408348708) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 9003074047650059616292) (lf 1138823)) (node (lf 127005875298439) (lf 1135006073083625524) (lf 127005875298439) (lf 127005875298439)) (node (lf 1040447) (lf 1144026466813460556) (lf 1040447) (lf 1040447)) (node (lf 942181) (lf 1130534362313244752) (lf 942181) (lf 942181))) (node (node (lf 110512261111941) (lf 3293509) (lf 1153051259327840312) (lf 110512261111941)) (node (lf 130304812884133) (lf 1144052852273938499) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 9371954891426951331886) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 8707754990291166740488) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 9298113855443775946768) (lf 12148170899) (lf 12148170899)) (node (lf 1504246260973486094) (lf 1130484879457419272) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657385143260282928) (lf 8560226076996030562318) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 31337759301641) (lf 117653516083224) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 1008916274136809496) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134471) (lf 1130531059885998102) (lf 14430134471) (lf 14430134471)) (node (lf 2105529) (lf 7674674279463350894614) (lf 2105529) (lf 2105529)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 1153052357631524902) (lf 2483134469)) (node (lf 101716705222821) (lf 918839882200670272) (lf 101716705222821) (lf 101716705222821)) (node (lf 869299194305118384) (lf 7896017206044386557996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 1130538762373087342) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3457359) (lf 9076843027138708570180) (lf 1155085)) (node (lf 61026049777679) (lf 900812294115098640) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399305) (lf 7379562420672666271798) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 1153052355618258952) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559501) (lf 3408255) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 117659019165720) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 1130484879725854732) (lf 5436448785) (lf 5436448785)) (node (lf 16980549875) (lf 7305649324896429572116) (lf 16980549875) (lf 16980549875))) (node (node (lf 532497) (lf 100066833752118) (lf 532497) (lf 532497)) (node (lf 12953526453) (lf 810742502201393196) (lf 12953526453) (lf 12953526453)) (node (lf 1843401) (lf 140754334023716) (lf 1843401) (lf 1843401)) (node (lf 14020088513050138345532) (lf 8781587010278994346006) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 1153030368069730352) (lf 1006706695)) (node (lf 1400875) (lf 1144019866924638272) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1153002877594271752) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3473755) (lf 9003056051943247773766) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 7822203192758487072784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 9298059838636526469184) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 8781713105571002810380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 864770297789153296) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 819750793317302296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1130494775464869902) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390070) (lf 8560226080294565445652) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 29140078338053) (lf 810742501865848876) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056383) (lf 1144009974139043886) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130531061630828592) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 7305703376888051138596) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 59926672416781) (lf 1144026463994478659) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 7896026214343152943150) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 8560081958509419560968) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387275) (lf 3309929) (lf 9076861048134287851600) (lf 96216999387275)) (node (lf 106114751783057) (lf 9297978747454954586128) (lf 106114751783057) (lf 106114751783057)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983726) (lf 8560027918612425900046) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832446984211) (lf 94568939094040) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 864791188308672536) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416787) (lf 1130511268542185492) (lf 16443416787) (lf 16443416787)) (node (lf 16577896681) (lf 9076536757075279380502) (lf 16577896681) (lf 16577896681))) (node (node (lf 8412526037914533249156) (lf 864786796906020910) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 900825489865244736) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1130517868833275972) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 9002902910864219226148) (lf 286725)) (node (lf 10847144907794593103878) (lf 1135002774548742190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 2072765) (lf 1135012670488936512) (lf 2072765) (lf 2072765)) (node (lf 17114587351) (lf 1130538759554515012) (lf 17114587351) (lf 17114587351))) (node (node (lf 40133852274697) (lf 3473723) (lf 7674737348549831868472) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 1008923970718318659) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 8265006131814288850990) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 7674674271766769500168) (lf 16577798375) (lf 16577798375))) (node (node (lf 95667176464522) (lf 3408241) (lf 1153051262549065832) (lf 95667176464522)) (node (lf 7084346957107568115856) (lf 9298023783451228373008) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707854109071898132620) (lf 9298122895628379537484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 1153011674090078222) (lf 7449976937) (lf 7449976937))) (node (node (lf 100065692762246) (lf 100060054863896) (lf 100065692762246) (lf 100065692762246)) (node (lf 100617327796375) (lf 1144014369366392856) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416773) (lf 1130534358286712852) (lf 16443416773) (lf 16443416773)) (node (lf 17249001657) (lf 6789194535126662774806) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335435) (lf 3260685) (lf 8707655927592038826022) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918834390481076278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 1135030262674980960) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1130534363923857512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3293511) (lf 9002902928456405270596) (lf 900812293645844612)) (node (lf 8707709976289488486540) (lf 819734300642705424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 9371765743541136310324) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 8781587002582412951560) (lf 15638012073) (lf 15638012073))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 9298167898639304491024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1130504670667014152) (lf 6510223437) (lf 6510223437)) (node (lf 111830139851395719213236274) (lf 1153049057485979662) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12684796045) (lf 138546786885656) (lf 12684796045) (lf 12684796045)) (node (lf 1405158271937331252) (lf 1008918473160097816) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14430036119) (lf 140754333909014) (lf 14430036119) (lf 14430036119)) (node (lf 1040507) (lf 7674728322658879438870) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9076626843361478115376) (lf 9463472261)) (node (lf 128104447385737) (lf 963875884313002048) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620096901296) (lf 7379517379178834346028) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 1153052359644790852) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 6641602564839673528336) (lf 105015240155303) (lf 105015240155303)) (node (lf 630859) (lf 9371846809433940754486) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 6789140486433576091660) (lf 8389500973) (lf 8389500973))) (node (node (lf 936845489248256136) (lf 89619861536784) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103916265447589) (lf 810742494416699416) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085524113) (lf 1130511268005314572) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549813) (lf 7674674278363839266836) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092313) (lf 112163273637964) (lf 6510092313) (lf 6510092313)) (node (lf 499755) (lf 963864889532268588) (lf 499755) (lf 499755)) (node (lf 1007691) (lf 1130517866820010022) (lf 1007691) (lf 1007691)) (node (lf 9445872513900345000124) (lf 1153049058022850582) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 9076734929752535203888) (lf 2617368583)) (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 9371900847131911159852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 7674521149379438624776) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988677) (lf 3408225) (lf 1153051260267364422) (lf 11610988677)) (node (lf 4362477615) (lf 6715425569931664982032) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 7896161332227578953792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909419) (lf 6051207674188580175886) (lf 909419) (lf 909419))) (node (node (lf 10182981059645284720644) (lf 954852740864573456) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65425170178103) (lf 963865983540641816) (lf 65425170178103) (lf 65425170178103)) (node (lf 46734814781461) (lf 1130517865209397262) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 1153051256911921172) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 900827139401121836) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 954862088324022324) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 140754334122032) (lf 8389402717) (lf 8389402717)) (node (lf 17249067261) (lf 9002803831672416895012) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 8781587017975575740452) (lf 548883)) (node (lf 96218610196615) (lf 864790095440904244) (lf 96218610196615) (lf 96218610196615)) (node (lf 532543) (lf 1008916278968844360) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 1130533262130511942) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 8560226100085774745656) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 1135030262339436640) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 8265042160611307880494) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1153022668803866632) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3178869) (lf 9076897092324469669996) (lf 9346855575561)) (node (lf 864788446912512144) (lf 9298059812248247402512) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 7449747527) (lf 9372081008709192351820) (lf 7449747527) (lf 7449747527)) (node (lf 7449944113) (lf 9076590795872761413646) (lf 7449944113) (lf 7449944113))) (node (node (lf 117659959222406) (lf 109955995164696) (lf 117659959222406) (lf 117659959222406)) (node (lf 7010591510958326464662) (lf 963875879145439256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1130494776001740822) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985321) (lf 8560081966206000955414) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 8707745999584586399782) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1008913531129298998) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362543153) (lf 7379481350381815316524) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 1130534364192292972) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3391821) (lf 8707800059272789360708) (lf 1006739467)) (node (lf 26941189349391) (lf 954842291477086224) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261412394) (lf 8707908112678497615880) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 97316511015053) (lf 3416479) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412517) (lf 95668786282520) (lf 64324987412517) (lf 64324987412517)) (node (lf 663625) (lf 1130531058946473992) (lf 663625) (lf 663625)) (node (lf 16577880275) (lf 1153052356020912142) (lf 16577880275) (lf 16577880275))) (node (node (lf 14765490316) (lf 139648916504600) (lf 14765490316) (lf 14765490316)) (node (lf 106115288719541) (lf 1144030862041055256) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255893) (lf 1130511269615927332) (lf 15101255893) (lf 15101255893)) (node (lf 2089211) (lf 7674737329858134196246) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 8560172052492199690288) (lf 10000375941)) (node (lf 128105521160329) (lf 1008911880586788928) (lf 128105521160329) (lf 128105521160329)) (node (lf 680003) (lf 7527136367765052981292) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 5534689829625983565832) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940491) (lf 3424599) (lf 8707800060372300988486) (lf 9731940491)) (node (lf 131403519221903) (lf 7895981161854204739600) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 9298122883533751631926) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 8707691942095406694412) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10109185075051545919507) (lf 107213659176976) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 103915996881045) (lf 918828887084204056) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329702032) (lf 1130533258238197772) (lf 123159329702032) (lf 123159329702032)) (node (lf 9298262528114529304756) (lf 7674728321559367811092) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 117660831776854) (lf 352291) (lf 352291)) (node (lf 11585104751533025017898) (lf 864786797241565230) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 1130537658029604902) (lf 1810635) (lf 1810635)) (node (lf 1720444884832141422) (lf 1153056754604359702) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 1153049059767681072) (lf 4765048839)) (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 9371954890327439704108) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 1153003977105915912) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3162467) (lf 8707908152260916215888) (lf 1171471)) (node (lf 4362477585) (lf 8264952072126085890064) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082829) (lf 9298122889031309770816) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 1153003977508569102) (lf 909359) (lf 909359))) (node (node (lf 14295408773) (lf 1008913528579162128) (lf 14295408773) (lf 14295408773)) (node (lf 65424633159703) (lf 819754091852234776) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1130538755930636302) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 6493992586751244533782) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229469349) (lf 1008900880973979692) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074925) (lf 900819992307105846) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130531062167699512) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 7305739405685070168100) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8707908128071660404772) (lf 1204357)) (node (lf 127004935774343) (lf 1008905283517022260) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523341879) (lf 963882481718313036) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 140754334302278) (lf 17248821457) (lf 17248821457))) (node (node (lf 110510650499207) (lf 3178821) (lf 1153049060304551992) (lf 110510650499207)) (node (lf 130304007577765) (lf 1144037459110920259) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 8265096203806836424750) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9076680864566774104072) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3309941) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557187603) (lf 9371864802941729341456) (lf 3557187603) (lf 3557187603)) (node (lf 5033746447) (lf 9372081019704308629600) (lf 5033746447) (lf 5033746447)) (node (lf 7315529777) (lf 1153029266276384782) (lf 7315529777) (lf 7315529777))) (node (node (lf 31337759301653) (lf 116559171977240) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 918844280247222296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540295949585891398) (lf 1130511268676403222) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2007225) (lf 1153018271696814102) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 8781713119864653971494) (lf 2483101701)) (node (lf 101716168335497) (lf 900825483422752832) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 140753327054956) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3539277) (lf 1153035866970128452) (lf 11476787339)) (node (lf 25841409253391) (lf 1143993478645219344) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490495625) (lf 8265096207105371308084) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 8781713103371979554824) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 3539325) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864341) (lf 109962437656600) (lf 64325255864341) (lf 64325255864341)) (node (lf 663569) (lf 1130538755527983112) (lf 663569) (lf 663569)) (node (lf 68727329415221) (lf 9002686729286012026900) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 204817) (lf 107213927809068) (lf 204817) (lf 204817)) (node (lf 12953526455) (lf 1135030259721961496) (lf 12953526455) (lf 12953526455)) (node (lf 1761481) (lf 1130531060825522212) (lf 1761481) (lf 1761481)) (node (lf 14020088513050675347548) (lf 1153030366324899862) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 7674737344151785357360) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 1135012667535679552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 7674512142180183867400) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758472331) (lf 3359067) (lf 1153035867104346182) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 6715398548333900709904) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 8707800028486463782924) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 810737552788455440) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1135001672419213336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718232147) (lf 1130484879860072462) (lf 7718232147) (lf 7718232147)) (node (lf 65428660084791) (lf 8560181044298291658772) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1400995) (lf 139649252352126) (lf 1400995) (lf 1400995)) (node (lf 2056381) (lf 963865989043896366) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1130511270421233712) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 8781397866791225835556) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1153051258790969392) (lf 13355786375)) (node (lf 24741897609229) (lf 1135019267223158860) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 7084369475098456277038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 7231916385199915925512) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154239499) (lf 3178857) (lf 1153049061915164752) (lf 3154239499)) (node (lf 97318524526737) (lf 7822239221555506102288) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323589) (lf 9372081002112122585152) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 7231862345302922264590) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691192343) (lf 1143993478645571600) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 963869282075574296) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 1130494775867523092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310192311) (lf 7674584207470803320854) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6641602578041397330052) (lf 1144008874291871788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 1008906383364194358) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1130538758749208632) (lf 14832804045) (lf 14832804045)) (node (lf 141304224555201) (lf 7305793448880598712356) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 9076861023945032040484) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1144013272338382900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 963886879764824148) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 1130537660848177232) (lf 827459) (lf 827459))) (node (node (lf 110512261177481) (lf 3342661) (lf 1153052358839484472) (lf 110512261177481)) (node (lf 130303739076749) (lf 92368640606224) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 7084369478396991160372) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 9076689871766028861448) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 3277175) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308936883) (lf 9371900831738748370960) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050588686) (lf 1130485978969063432) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657385142991847472) (lf 8707800029585975410702) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1677893641) (lf 123151745048600) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 1135017065582231576) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134423) (lf 1130533258909286422) (lf 14430134423) (lf 14430134423)) (node (lf 1908921) (lf 8707691947592964833302) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 7231952435987167510576) (lf 4630618117)) (node (lf 97318121808009) (lf 918841539252813888) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595545776) (lf 8264952087519248678956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 140754334629998) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582155) (lf 3490127) (lf 1153049061109858372) (lf 24740152582155)) (node (lf 91277957943850287122169894) (lf 918826692624613392) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035209) (lf 7896071254737473241142) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501035) (lf 1153055654153191432) (lf 8389501035) (lf 8389501035))) (node (node (lf 114910844559497) (lf 3441023) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740197) (lf 123156577386520) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1130485979237498892) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 7674584206371291693076) (lf 16443662517) (lf 16443662517))) (node (node (lf 794641) (lf 107214598897718) (lf 794641) (lf 794641)) (node (lf 12416622761) (lf 819749701456150572) (lf 12416622761) (lf 12416622761)) (node (lf 123159665344712) (lf 1130500274633703462) (lf 123159665344712) (lf 123159665344712)) (node (lf 114852565098911132447113276) (lf 9076734915458884042774) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 8560226095687728234544) (lf 1543577607)) (node (lf 3154485291) (lf 918844288233209928) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 9298077842039919706156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 6124994647185017716744) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3490139) (lf 9076843028238220197958) (lf 112709673787525)) (node (lf 8781505959233624260750) (lf 7895990169053459496976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930401964) (lf 9076861010750892507148) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801122323) (lf 878307490117713936) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 864786790262095896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 1130500273023090702) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 8707800032884510294036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 55528894341157) (lf 819749701120606252) (lf 55528894341157) (lf 55528894341157)) (node (lf 1466539) (lf 819754099502661684) (lf 1466539) (lf 1466539)) (node (lf 1126021967398977738) (lf 1130533260654116912) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445881521099734106302) (lf 7674638258362913259556) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 7674728341350577111096) (lf 11208417415)) (node (lf 33538124849165) (lf 963886874261880899) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 8264961095818015064110) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 8781442887394336833544) (lf 7986798663) (lf 7986798663))) (node (node (lf 96216999387271) (lf 3342697) (lf 1153051260938453072) (lf 96216999387271)) (node (lf 106114751766697) (lf 7379562399781945344016) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886822541) (lf 9298167929425630068808) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 8707601871202370748430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838921751) (lf 107213926793240) (lf 5838921751) (lf 5838921751)) (node (lf 135802505339063) (lf 900819985864507416) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916693) (lf 1130512368053829652) (lf 14295916693) (lf 14295916693)) (node (lf 2023669) (lf 6494001593950499291158) (lf 2023669) (lf 2023669))) (node (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548469) (lf 918839888374759488) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 1130531062973005892) (lf 1810637) (lf 1810637)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 1153030367264423972) (lf 548871)) (node (lf 10847144912192639614982) (lf 1144009973803499566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564735) (lf 918844286421270600) (lf 1564735) (lf 1564735)) (node (lf 139653010940118) (lf 140754334285892) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 9739988966106397196292) (lf 3506491) (lf 8560181064089500958776) (lf 9739988966106397196292)) (node (lf 90673421238059478307651596) (lf 1008923977362178134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 9298023799943902789678) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667176464518) (lf 3457393) (lf 1153052362060709992) (lf 95667176464518)) (node (lf 864788446912544936) (lf 7527172381168909221904) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854107422429315212) (lf 9371909871923351961676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 6494001589552452780046) (lf 7449976913) (lf 7449976913))) (node (node (lf 117657878806662) (lf 105564055535640) (lf 117657878806662) (lf 117657878806662)) (node (lf 135801968418983) (lf 900825483422728216) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295802005) (lf 1130537656821645332) (lf 14295802005) (lf 14295802005)) (node (lf 2023657) (lf 7231916392896497319958) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1597579) (lf 3522835) (lf 9076590809066900946982) (lf 1597579)) (node (lf 97318121824421) (lf 954863182198366262) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325167) (lf 1144037461929738336) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1130537662458789992) (lf 1892581) (lf 1892581))) (node (node (lf 900812294115631238) (lf 3342663) (lf 9076689904751377694788) (lf 900812294115631238)) (node (lf 8707709974640019669132) (lf 864770297587499024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 7379562419573154644020) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 9002947931467330224136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 9371954874934276915216) (lf 1482805) (lf 1482805)) (node (lf 663629) (lf 1130511267736879112) (lf 663629) (lf 663629)) (node (lf 16577896691) (lf 8781713106670514438158) (lf 16577896691) (lf 16577896691))) (node (node (lf 12617678988) (lf 138549404860440) (lf 12617678988) (lf 12617678988)) (node (lf 1405154423445291032) (lf 1135019264605519896) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16577650839) (lf 1130494776941264932) (lf 16577650839) (lf 16577650839)) (node (lf 1007731) (lf 8560172038198548529174) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 1153022671488221232) (lf 10000343173)) (node (lf 101716705222793) (lf 963875879145463872) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 7896026213243641315372) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8707502788712033533960) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 1153055658179723332) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 7084324422609508073488) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167996939) (lf 8265060179407863906358) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 7305649320498383061004) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248239752) (lf 79169333690384) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 819749693805658136) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 1130512367516958732) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 8707691946493453205524) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092305) (lf 116559508168788) (lf 6510092305) (lf 6510092305)) (node (lf 516147) (lf 1008900885806055468) (lf 516147) (lf 516147)) (node (lf 1558312547454173258) (lf 1130531060959739942) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9445872513899808129212) (lf 8781713111068560949270) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 1153035865627951152) (lf 4764852231)) (node (lf 11611234443) (lf 1144024264971190339) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 9298122878036193493036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8559964864919107715080) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472325) (lf 3440993) (lf 1153052359779008582) (lf 13758472325)) (node (lf 3288719377) (lf 7379508356586416799760) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 8265096213702441074752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909415) (lf 6493929531958414721038) (lf 909415) (lf 909415))) (node (node (lf 12147925139) (lf 963849490866397200) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 1008901980485435416) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 1130531059349127182) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783959) (lf 1153052356423565332) (lf 17114783959) (lf 17114783959))) (node (node (lf 95119098552453) (lf 918828892922937388) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575925) (lf 963869287578779700) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1130511270958104632) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 9076590807967389319204) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 9002947946860493013028) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 864790088998453300) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523358271) (lf 1135017068535447624) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1130534361642156102) (lf 17248821471) (lf 17248821471))) (node (node (lf 9740205143287027277830) (lf 3408193) (lf 8707800052675719594040) (lf 9740205143287027277830)) (node (lf 130303739125901) (lf 1135030259721961539) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 3195253) (lf 1153055660864077932) (lf 1140973581)) (node (lf 864788446778294416) (lf 9371846788543219826704) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436399631) (lf 9371909876321398472788) (lf 5436399631) (lf 5436399631)) (node (lf 7449747505) (lf 1153018271159943182) (lf 7449747505) (lf 7449747505))) (node (node (lf 963870385950048390) (lf 112161125400600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1008911876090232856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 792716006044074006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 8707655918795945803798) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1089541) (lf 3277079) (lf 8707755006783841157158) (lf 1089541)) (node (lf 101716705222823) (lf 1135007172595253302) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1130537662727225452) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3440973) (lf 8781587035567761784900) (lf 9597722763)) (node (lf 26941189316623) (lf 963849490866044944) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 8265060178308352278580) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 9003056017858387312648) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 3441021) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286613) (lf 98967321215000) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436416017) (lf 1130533257969762312) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 6789077440436839301140) (lf 16577880243) (lf 16577880243))) (node (node (lf 120958896734348) (lf 139646432993304) (lf 120958896734348) (lf 120958896734348)) (node (lf 101717107974313) (lf 1008923970718318616) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761493) (lf 1130512369127571492) (lf 1761493) (lf 1761493)) (node (lf 2056435) (lf 8560181045397803286550) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 8707746005082144538672) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 1008911876090257472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 7896071249239915102252) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 6789068426640514777096) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 3473751) (lf 8781587036667273412678) (lf 95117487743115)) (node (lf 131403384971431) (lf 8264916043329066860560) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 9298167919530025418806) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 8707745985290935238668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 954857684640038936) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008921229187940496) (lf 1130537656284774412) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 123156577935456) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 900815594260594734) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130538757541249062) (lf 2056413) (lf 2056413)) (node (lf 1720444884832141374) (lf 6494001601647080685604) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 8781713125362212110384) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1008918477656555596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528711) (lf 9372080991117006307372) (lf 4899528711) (lf 4899528711)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 3195235) (lf 8781695128555888640080) (lf 3154255887)) (node (lf 11215908654132681342992) (lf 9297969740255699828752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713566560397) (lf 9371909865326282195008) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 6125057700878335901710) (lf 8523735147) (lf 8523735147))) (node (node (lf 14295670933) (lf 1134996725959720976) (lf 14295670933) (lf 14295670933)) (node (lf 93694038668630720082395158) (lf 864790088797028376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 140754333843470) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310421687) (lf 6789140491931134230550) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905424130181) (lf 1008913530458210348) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107765) (lf 918834390816620598) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037)) (node (lf 141304358772929) (lf 7674674287159932289060) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 8781695104366632828964) (lf 1335429)) (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 516143) (lf 1008918477992099916) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 1130531063778312272) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111943) (lf 3195205) (lf 8781713129760258621496) (lf 110512261111943)) (node (lf 130304007577741) (lf 1144037463741677664) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 9371909855430677545006) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1153029265873731592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 3342709) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717953587) (lf 7896161305839299887120) (lf 7717953587) (lf 7717953587)) (node (lf 7449665551) (lf 1130480481410842632) (lf 7449665551) (lf 7449665551)) (node (lf 7047094321) (lf 7674737325460087685134) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910025) (lf 116553870237720) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 954873077803057176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540278906820018198) (lf 1130512368188047382) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2105577) (lf 7231952421693516349462) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 128105521160359) (lf 900827140743299136) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197728433) (lf 7379508371979579588652) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892515) (lf 140754334613612) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3359055) (lf 8707908145663846449220) (lf 13624270987)) (node (lf 61026049810447) (lf 783718703803252752) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 9298167918430513791028) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9076861008551869251592) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 112161460944920) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 140754333794312) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1153003977911222292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 532505) (lf 95668787241006) (lf 532505) (lf 532505)) (node (lf 12416639145) (lf 1144037459110920216) (lf 12416639145) (lf 12416639145)) (node (lf 1843413) (lf 1130537657895387172) (lf 1843413) (lf 1843413)) (node (lf 14020088513050675347516) (lf 8560226081394077073430) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 8560181059691454447664) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 1135014321366990912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8559955857719852957704) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3391835) (lf 8707908146763358076998) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 7084333429808762830864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 7896107289032050409536) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598604) (lf 8781587004781436207116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1144008871808172056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 1130485979371716622) (lf 5839151123) (lf 5839151123)) (node (lf 69826975031351) (lf 8707754996888236507156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 139651064332414) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 1008901985317683246) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130512369932877872) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 6789194542823244169252) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 9003083061446384140336) (lf 10134610055)) (node (lf 26941055082509) (lf 1135019264605519939) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 7379517380278345973806) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 7305703361494888349704) (lf 7047274535) (lf 7047274535))) (node (node (lf 122887) (lf 3211625) (lf 8781713142954398154832) (lf 122887)) (node (lf 106114751783081) (lf 7896026197850478526480) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724033677) (lf 8265060189303468556360) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 7305649321597894688782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838675991) (lf 1144021517400522768) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 1008905279020367896) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509764628) (lf 1130500273425743892) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9372058511608756486326) (lf 8560027923010472411158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526040113757855906) (lf 1144008871808360492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581245) (lf 1135007172930797622) (lf 1581245) (lf 1581245)) (node (lf 16980353237) (lf 140754334187576) (lf 16980353237) (lf 16980353237)) (node (lf 17248821441) (lf 7674728330355460833316) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1153051257985663012) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1144013269854871604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 1135023665605214292) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183))) (node (node (lf 756683911430455428) (lf 3162439) (lf 7674737355146901635140) (lf 756683911430455428)) (node (lf 6936768500368374268044) (lf 774698303697911824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 1153030365385375752) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361882121) (lf 3309943) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 8265105194513416765456) (lf 12282388627) (lf 12282388627)) (node (lf 1504262754050555918) (lf 1130493675550572552) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657384043480219696) (lf 8781587005880947834894) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3825410069) (lf 123156241842200) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 1144024264971190296) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038151) (lf 1130534358420930582) (lf 14967038151) (lf 14967038151)) (node (lf 1153056760913526968) (lf 8781478923887937257494) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 7305739412282139934768) (lf 2483200005)) (node (lf 128104984289445) (lf 954868685058244672) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620231151800) (lf 9297969755648862617644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1130538762775740532) (lf 1990851) (lf 1990851))) (node (node (lf 42334217674763) (lf 3539279) (lf 8781713136357328388164) (lf 42334217674763)) (node (lf 91277957943850287122169870) (lf 963862688898400272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012041) (lf 8265006136212335362102) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478797) (lf 1153056753664835592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 792713258540826760) (lf 3473791) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 138549740404760) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 1130494775330652172) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 1153018271562596372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794689) (lf 105564391891008) (lf 794689) (lf 794689)) (node (lf 12953526441) (lf 900814494748966956) (lf 12953526441) (lf 12953526441)) (node (lf 761939) (lf 1130504672680280102) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 1153035863883120662) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 8707800048277673082928) (lf 2617319431)) (node (lf 3020251147) (lf 963880277192015939) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115943859833552900) (lf 9371864818334892130348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 6789077433839769534472) (lf 15638241445) (lf 15638241445))) (node (node (lf 11611021453) (lf 3539291) (lf 1153049061244076102) (lf 11611021453)) (node (lf 1450033) (lf 8264925050528321617936) (lf 1450033) (lf 1450033)) (node (lf 59929625468997) (lf 7896125303430559924288) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298226494919463764140) (lf 1153051256375050252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 900799095143686160) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 900815587817930776) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1130504671069667342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 8707908119275567382548) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773132750418740527108) (lf 864785697394393132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 2056371) (lf 864790095776448564) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130534360165761072) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 8560081973902582349860) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 8560172056890246201400) (lf 13355901063)) (node (lf 59926403915789) (lf 1008922871206674499) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 9371765740242601426990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1153018270757289992) (lf 7986798631) (lf 7986798631))) (node (node (lf 783705509597364358) (lf 3457387) (lf 1153052360450097232) (lf 783705509597364358)) (node (lf 97318390276241) (lf 7527136352371890192400) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898132676) (lf 9371954905720602493000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663150) (lf 8781388847497343172622) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84023517546404981246148614) (lf 95668450738200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 918834384642424856) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1130517865612050452) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 7305658333195195957270) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368103) (lf 900827139535339566) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 954868685393788992) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 1130533261996294212) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p38520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb493a528f8906127434d864b1fed4a3601a80311d914a2e93788a2a51319f42c98474a50f497403088fb011a4a16470881ca50701c405243958d2201d423f439387260f5c1ca5281808a04ac92151e38392478a93ac1cb24e949fe1558106a4fb169423f527b802a00440c252798022061a93bc1cb040a483c04652758cee01a4103527388a211e2938c1cb029606541b3820702fe213c937c901105d49b612684bf014d49ae03d847c86bb1d9c3b4818886b30d741e88358a2d702048b552698b4611e2933c3eb07ce0fa461f52658b9e172421287de831b011404f801b01d506260c6801d031146f63b491bc8dc3074402781f48dbb1b8431486dca4c70f541e787e70fc14986498885b9212216a92fc1a9029e44d242fc89310bd497633a869aa4b7097415f52598cd607f22bfc57f0bb9495e374837d8a6a0bac2e0437786fa0ddc1f1525581823b52929c1b50376261a928c4230719493e0a78186a49b189c31486faa497198c27e86e0a49321240798204a4771eb40835131857e1e948984857a476215a923c14f02e1491605780fea48702bc07552418dd241e291fc1b516a548f682f90610e0a41728fcc3cd23f224a291dc92d127548be0b4922ea473074c91bc6930449476620f91d8a46b0efc0545233928622261e68893111148c649e8877924621da917c5f9035548b60de81b503762e3a915c41f0df548a6493890ea44f02bc08047d58faa1be2912c1d504ce00b2911c369040d488620f843aa43f0aac37e521d803e190a90dc2c90df9486622784650026134a90bc44900da11d2489c8431202244a90ac31907c5391608c8e44a427074c3478642a423081c907c6ff102948360ab859d0abd482e3eb8106a41315e48fe483f811620fc48dc927102d21b648d886ca40f1bfc47a5205892e122c694520384ca0b4a900cdf30662361a8ffc92f118b248c462512b8f4644aa8fec44f096a012c23351fb8c861ebc39685dca3f324e444051f7881610ba8fac3eb0f6d47ce2f287b4a3e3111c22d51ef924a227a8f6c36917d907860e481e08f6f1e8c3db4f2f833a065c0d18f2e8f6b1e8c3da51eb955e05f455251e98f460fbc3db47298f5e1ca28f3c4470c96124422d51e590462102394c7290bb9478e198864d007e078a8f0c3a723bf2124492887aa3bb1eb430287750fbd476e1f886c90f75474e30191d2a3b3099417982d8a3af1eac2fb87430f9147562f586c32255474e3d687ef0f8f10843f04727901a20d2222c5fb0f8d110e3d587c50f8e1c9c3308642815311141e78442814f02a400880a6a3a301c405351cf80aa118a8e6c023003a0402400c00f10021ffa8e5c6b509a5471e03f91c6a3931eb43af87df0ba21cc28a5c2f32295471e22885a90d2212028e2c4270fc5470e32f822d0d4d470632681e0908f114442351bf8d2a46aa8dec4250fb9200e0e98689046608823fec87b10fe1ff4401891911f246ee3ae861b0d35465e0038001232d46e618c838ea36f01540b8434f8cce015c148834f03f946d68d0887ca367249447a51b184e20c2a8d7c14f03151f8e3d687e2a35b240443f519d88a246728d5c4a32321469e22781d100ae00b248ad1a70d3520a64938828900f201c48a51a99ad617728d3d1a111ed4696335805708c9468e470889aa343249c41f519f87362cba8cec5a5094611ea8cdc4a523331a1c8c848478b4a128c23f482d82a20f8a404c809108d0b16404882c85830b1416083e2a32f192c34d915f08b9465605b8100a327114423d519188a211f28c7c451231144ce011818e906f203c41b48bba26622ea8c6c6af0df1462e8b98928a3131a5423e518783a608928c2c14f030944562f99114916f22dc49c88e282db05b40b4802ca3071a448c0c451090145fe228917d8d2a12028bdc1d30d2a08928bcc3f70881208e48d8822a2ef0fe4220471f8c96194438f5175877e2d028b9c939116d20ae480882aa2e317bc280516f8f561f1a8b6c927112d45ae34a8222919324e4464480f901e22ea8b4c92d10ad234647588d0901b2034466487991a223ac43c51678bfa45961fb81aca2c7226c4708844a22f17f488b515d8bfe45723eec7ad0fb9458634d915f912e249c47b515d880a06b28adc6af0db1456649b871aa2af21cc491892ea2ab1a2c37c515384ca0b528a8c6330c721be28a7c6270c521be23e6c6e90f9a1c7638e8937926e24e44814907901e241a8a6d12312511f363d286e90f99452e1fa843aa2930e5c1ee82dca28f07540eb83e2a28b09941525143901610ba8a0c1e507f60a7a438c92d10e144fe22984550bb944f62a98572a277154c2cc5129a2521c7a89cc07f08f944de362828692570c64409c26507f60f8a405d127111d17063d183f10d8a1c6c48189051026202c45b892b0b8144d60d681a907fa05c2448c66708cd1c0641e86ff924a2122083c6ff0c621c02082c1050036041a408c811112121a640888688fa31e943e848ed8ffa23b43125131a2621f42899c909127d44c649f886592122192897c2bf1206218649c8860a25b053c016512b8e361eec894c905224f24b44954833927220ca892c941107323ac41c5123927224da890c3d1071d447e49b893f1026203c49488bb0b831eec2e0851ca23b0ee488dc3f30875446649b89391119445e0749115880206b2889c4cd09fd) (ReplayFast.packedGroup 6 0x222c40f9365834606929b1c10d0115069603081a4a6c34aac968535da01223f49ab935aa6831ba480652d180fa074c1c59236844b402434c82551fde39c403084491eea066c9ae808f011a00bc01b8033251a3fdc79e9341044a404494492a1123d08960e9844909023f743499361123e23dc493889725520894955c2c705924b42954c10b09023f74738900900364aa495592bea6c3042c10580f1020a3be248fc44f201219d492e92a50c8a247c805535d9ce23dd480480610892207c44588a711fa4a24808925d0c924d4e3be900ea37723f449091ba8fab1f548085351903e20c4949534983a64d220d2c08f034a02329a2c69108a24d7294fc2d126c146269a99010890349142404b3983964a7a240cb3908a24d447388fef090216d42d185a520223dd40cd836b1662462498544819fde39c40d18b3908a24d44738936b1e7a00cc9b19365090616e424e8ff7262e1df48089345011a01642405365a6c611449b2807f08fd4d8e9b19008a6cb00cc7f7845120123dd402e9367092a3fdc9af9364a6cf1144804808d103a2384428870d26ce4034346847ea6d72ce422893511ce24dac9b7917d80b2017c8be8fd2a6df12747fb8037090602349a2936da0221e0c809536b88a2402459a84951fee161c02a84670c4e11e29b4c07f08f54d9e804808100f63f4c9738ef8a6cb11fc9b1c68d26c31c34806535fa012020495b8fd32572403a9a7c05f269e074c7e95345903e222c47e9344a6bb020424053558b8e2336466892311b14d3e02f805d1fa63dd49a4c37f22d54b9e33b92c6967339c48048ffd091e018459c8795201e4d5c47d88e1103a4d3403084490f164044804848f0f2a403c9ab88f5124a227c9448f750cea11d42c888fb11c22074424814f25ce4d247fb805502e20ec49a7818b1fa601dc9638ef8967339c47fe9009091e4d447f7935d167216d49aa535da012123c01981a1250e19249add00f0f1e404a59cce711fde068c59c52e780c24024247858725ce3fdc9a4925ca6b304740454b399e7a39c49a88ffd00c240242478699166a2cec9a085bb09822ce459e84570aa617842b888c3125a239430553578c9249729aac1a316694b6e34992daa6a71a4c3ead0090e261c348059013201a1abc3ea5351a0120b7c34c924504b14d3e80486730892123c0308475251216447ba807d0316053c9a6cf3d00664d2e0ce808ca69300dc47d88e1103a04940455347a2be49729a2d009268719cc9475189810246229a0d009091e11242b0858725ce3fdc01b845d1236023299fd20f010d4cf64298625111623ca99dc48323214bae03f92ea8afb15f42ee5139a2723dd299cc07b244d4cde228807f0b5211fa938c06924e1477e8ef83a888fb114403a847ca61b017c33f930ca66b1144040847ca6671a0c353533184961a9a997c1a1066a4ca2996c04b01494cae329856d0e714ca61b491e124454c9e0118108a64b011c05252c98cba4b22991c8530e72222c48b428b80da0a2a990c6030c2d4b262c392c8910324e444083cca63f4b9c8fe8ff6a58f072c963531d824a023a98ac19b26294c6e97392cca63318e437e528b8b260dac94553179e7a3fbc8078359066a2f962b68be4a62b0234907931386ce4b3a988c047014112b62288687095a11f2987c1d322d54c3691187210eba4b94429530b8eda0e4a984cf3d1fde403c1ac833516e14c1e0c88f3ca60b113c2335303833e3cf2145d2cf24460d7c1459010a60317e40d452ff8c521bf297ecafd25f70fdc0d352f99fde3f742168b8725ef0fdc21d4bfb97da4bc45fd52f5883e10ec979c3d305a54bc620e838d07a210ea977c367040d247e27e846889f7113c02884fa8c3b187430d86190b264a241b588a5123e1d72973c5870b124b9c7fb52238396488a976c14b02fd4bae3438451095249f2974c2ab02054abe224836d25124b3c95788a489f713f423242c389f613bc2ee428b8b4e062a05ac2c3051602d413752e78ca6403a972c88b12414b8e49388ef0c49247e470891e9137074c1114807900e226a970c19d1e794b7e057812d02054b760e5805f244719fc91140918d5e1b6a047c08f0002024296dc38104454b66223803708b94b5e35786fca5ab10b41d452c9889e4b22969c26d07c5246e48d8896a597072c33f836d040d40269659008a5a3403428b8ef8a593015496452cf83961a0410352cd8ac2161c22e8ff6a5971e5c80952c98966119a908c1cb03360d9c908808ea58f0abc10248038592200a962c2c904414afe95f8e7100e201bc7ba92c383623be2960c247014d4afe805810b0226049477c8fdd0e0a40341668104a57b1c843ae52498396492295dc8fb0d354ae61b3833523c249d295bc0110042199c95ac58508cd4ace8b688a0a56316241a58170a55f238442852ad8ba613fa955c29701d6135427e8ff7006e116a954c0110036191c95452a7852e4a9a954d00b0c960a5c7fb92a789fa03aa952c6470d354a8e34587770c721c0a2d0c5a10b3a1772950d1ef11e949163cd9012834b042c0198f3d029e00dc7fb844f251a00bc6d9812502263f7477c80af005a075c0ea81a507c60b2c922529f8562081294ed2271df14a6e040918ea533111c03584870b264a2e944928b02fd4a5e0cc8feea52b199c2c291fc9123113c448529380ba05fc001808ca523)) (q (ReplayFast.packedGroup 6 0x2ccc2dc80a90f1e4c5a131c1d32556145c110868f2019057602090090c96069433a84491b6208c47ee861d20221a6c47b88f511f2249c492890111de225c3ff889f10fe116c22e84750bce13142b285c711ba23ac443842d07520eac1b183650eaa0cbc0ae83cd039a003c13186248c37069494a84b5261112067f78f3d1ffa06940a588fd20221f547e980730902186c7fe8693118523f6224928a9187074c9b5461b9e7a052c7f781a520123f743ea8fd3166a12d47fb861b231112067fe92c3034a3cf47f787d51fa608c47ee81d30296402446184b50901230e7f78fdd085a4c245c3881d8f1e02a23ead009255e4ae49a990108c3b0104804864b0cea112430e869a89033fdc240861b20224a7c91b461d91ee249c44b845d0ada4d4a30dc36b25311206804835f04264a643ea41219d92048497e4375a48a3fba111c1d3044608841ba82c088f3074c96d41a59ce240240d28483092a123c7fb8ffd089e11e402c805f00ba3f4c7ba869524f911e67389009034a12547fb844f091e3ff424184811fba186c40e858700aa119c31786270cc6199c805900f08f216442d185a520223dd4339861d0e421d7448e8901109e49d47e98705045e0204962900c903b39c480481a5092a3fdc2478ffd090620742d2844f26d120767388f3d0066186c80481a5091e3ff424184811fba3dd40a58193103a16442d190110c3a05fc4178901109e49d494d8fd2903b402473881a5091e3ff424a8ff70906230c80888fd00f6020477c8fd3103a4a4247ed0091ce206942478ffd090612547fb844f08f5230e22788a38d2249a240ec849124a205404392bf021a198c27d8ec88c3739c480481a5092a3fdc227848f1ffa120c30d858700aa119c31391391ce240240d284951fee113c30d8587090601542338667201e189c2478ffd1fde20742c885a320220dac98693351fa520767389009034a12547fb844f0c36161c241805508ce189c2478ffd08fe01ec961461b834a120c7389009092a3fdc2478ffd089e186c2d293688c373fbc7388f3d03420694804848f1ffa3dd40a5861b0b22168c808867306d605fc418888b12421d74390935a8c37069424190091ce2123c7fe8fef1e7a068424a8ff71eea4d7c227869908fe1a4434a9011072609541b58b308b1724b4461457f80fe45fa1c1c7290bba055c2af4381852e492a112c58b0afd06962408fdd1ce240240d282250b22168c2d290111eea0e0c7f7861d0702222c40f88310c3518761af836d1fa608bc987461b832e4a4a1c1c36b03360e044459350870319cc8dd4225834a12047ee8e710c36089402f934f045e3f4a112c61b034a39c4804916b1eea0e0411290110ce64d3403f9009235e0d7c1bf8fd3039618741034225870206948b58f7500fe186c7388691070608944514381834a45ac7ba807f08a2402440f881d0702222c4708fd311fa21440e58677040e0d7c0c580150d364a3c32286490c96403c95a8ff6a49315b48bec44708b945ae30d900924923f4c33b916b20224a4430ec853111623f434d86490c3945ae738916b034a1a448be52499ce245ac0d2869522fb065c451516b8c36402440e88e110a20e047e992910f1640421c0c81f111623f430d81a508a212047ee900903a6020434a822f08fe45ac1c092488c3706942288e7122fa40247f7928d202219cc0d2861b0d2a3f4c91188532026222c47e869b0c921e3c807528d89023f74738928d00be017402d8fd31eea3be416392d0a51b0694348861b8c3639c40d188a3834a11447389009011e023401b8033251a3fdc79e849d0b0e473c23f84fd257d186e0d2845109023f747389009103e186c445805900be017402d88fd1fa63dd477c8695058e11fc96892488c37069422884811fba402440f881d1116238447e8851114601fc30d90110ce6488c9478fd30d2a11fa30dd0090d224cdc94786710cee403430d8fd2a53b072c10348a3903a2384428881f111623f40d2845120123dd448f8fd301021a54451847f24934d0c808491f839619dc97748a3a68a069205ac6b3016906967fe9245034918763ca900e8c370b249684225a35e4b820d2c2251fa63fbc7388061034a207430e88e12022214491141a59fde39c40d18fef044a3f4c30d8f751ce201848048675034a023c4518077112a3be44929248914739c40308449034a023c046801125524a3230ec1cb201219d440f881d1116238447e8851040a0aac952900b0dda403434592d68c3739c403090090cea112498a9211262600bc946810b1096249c44b92a901e24a72112cfef1ce2018480486750892186c2c88475114a227c470892511f62054112901124ba18749ae4225a01219d42248e7100c2186c2c8847511462404417889f124a20544508927112e074c1128fef0b4e1a4c7ba819b2526023c046835f005e4a3495482228c3708947f78e7109023f7448f8f7500fa4d84808936703a6402433a88fd12424aac92e8221043a186c347835f26821d6a48fc2251fde39c40cd891f2022164c59d491f83a608947388061089212047ee869326ca222c40f808f011a00bc01b8033251a3fdc79e8587123e23dc493889725524dae9558220a6cb1a4c0e990090cea23f4955822100f23be428b900d254a4b5c805535d9eea01f49b24225a0121a6412a8fef1ce2089403e935d26cf) (q (ReplayFast.packedGroup 6 0x1196227846488c3113c23048538d224cda05ac1d501691ff621291dc88f702048bd446f889e46920d2c06700da3bba090c4f708c902f61ee83d9071d001623785b508f63ff400281a5024201b47e980bd00e21ff40c4837f1fde067c9278f3c8ffb11cc59d446f824211ec7fe800500ce3be40d280bd00e240248e880a50256012c0238ff71e7a121c59a9301034e30241fe815f17c1048623785b50241120610581048243069423d8ffd000a01b47e9823500ce3be405e80710242026409584810ffa46140d2847b1ffa00140368fd3046a3fbc1188f3d033e4be41e781a68ffb069423d8ffd000a01b47e982350242026424082311fba3fbc0338ef9085a11bc2c880bd201219d40388db306be0e2c1c481810416404497c81090ffa067c05b83a51e7a1684193858302e1120623d8ffd000a06940368fd303a602f40389009090e3fdc240844f0b0e118c8fe8663110d04860d2847b1ffa00140368fd3046a3fbc1188fdd017a01c480480a10096011c0228ff7090e10b4090446f817a062423d8ffd000a06944298099013a01b47e982311fba08d47f780bd085a0004224900906be0e24461846f25f249740cf88f711f23cf44938901029e225c43f92cd121d11be23d8ffd08de0012429c47b1ffa00140368fd3034a08c47ee80bd00ce3be4804867500e2214c0508483118612d492e8ff711f2465c480856110fe227c0c58023253e040a44fc47b1ffa00140368fd3034a08c47ee82351fde10b405e80671df201c41af820b074a0ea40818327033e008c0b88f3c90a7004c00a81030416062a240cf3d08f63fbc0cf8480905f04dc04f447b905e11440d280bd00e2169423d482f89560692154c071249d081e33b81cb065e081a05ec1a5017a01cc7ba82a900d63ff434a9191034a3dd4154806b09563ff227dc07303a608c416382208553069405e8073000a13ec34a933a85470a8c1e982a8817b3dd47e980bd034a01a40028075095620bc4298fdd034a4024386889f2019214e0d28247264a4c1a417c1a500d200141ca901106da402433b927510a6213c4458901124220bc477817f0292052c79e804725624af480748ef834a12ac03a88cd88a2164423d47ff82624b0205ecf751fa601a427d8483000a06941ca8393252e3f4c7f78367201249d442589270ffe0694034800500ea072c34c8b31130a09444668ef902624c440508aa51e7a004c017804502963b2400780bd01fe0bc45a348cd834a01a40028075119a212480648cd86ce40240d28069000a2cc403a82bb16b6404c17c878f2622403c95c8f3c89f713ec7ba489f895621f603a88498d1a46423adc075231d13ee0d28005072a4044461900909f61aa6339832f252113ee0d28005095601d48c78fd2872b12ac22885a30729119e35786d6851719d442491b324b9098e33184fa800b4914002415d884624aa002c15d1ffa40247f780050906121c7fb9303034a012c2278fef0b0e119c231862f0cc623345974005800a3fbc0ae8ffd05164c0a002c15d20123ff40d28fd303a601cc0028483090e3fdc02580a5046a3fbc98181a500960284227858708ce118c3318887165d00167e988fd248a3fbc0d28f3d008e01cc7fe800504c50dd613880c4800b3cf443e81a500e605748048ffd0cea112492e88f5124a227c23a8591000a0dd48084005a0123ff433a844910fa497447a8925113e11d42c888f9120221fc48c88f7124e225c47792891eea0694039814f03160d7c43e8047085a0e9419381710b124c6c80780050e4218943ad86a90dde1f2c8068db18d1e1be21bac375165f06647ba4375829e0dd2487c3a5064e05c247ed24502ba067c7f748c3834a4024324864b201e4a547fb487b9116214a424c1cb0892212444f820708ea20c61af85698b22062a1bac38b031505760ae8ffd06ea402433a88310906121c7fb844f0b0e473c0d29295201e47f4317866311863f4c4668f75008e0d9c48f8849124a21ec1d38327202605c43c181490ad24042466c04700e2221c05048c3a0160694023900900e6029411887131fb9221e0a7802d01c217f42678504906320c47e98375051721f40d290090cea1a6c47a89251092247c7ba8071029e0a2a418d245034a01cc023883104c73f74118809f0262098a418cfef10623dd443e90090cea112434d88f5124a227c944918890630694039804710623f7411892830b6a493a418c87d201219d4418869a90fb069480486450c964c7a418d009029e19d422488f511f22494480889f10fe11d42c8818b06be4b523eac04b096a4a0a0aed24502b9186e30291c482bb12040ae45698e420dac2c9817f0eba4b9441844819e7a3fbc0d290091ffa121c7fb9295201e0cd41ac804b089e120c34c84811fa64ae45978f7504a201c40508137260206a42fe846289034db40d2848320123ff42438ff7009601cc05282311fba3fbc94a900f0c921c8421683ab10fa249c389890f20161ce4331856123f905767f78f3d20123ff433a8db10902186c7fb864b02ba3f4c1b2845da4ba116e020844911ee23d44938925112e227c22d845d08ea15a42b284c50c3b171c466859886cb488c197d2070d35057679e81a509023dd430d8ff700e23fbc7fe815d065e0d94131c2631df10d960d2807102620b1c04f83638026040a197c61b1fee3fbc7ee842d166a) (ReplayFast.packedGroup 6 0x3b8a1c0c479000a0e047b78247012e120c25091831ed50e0623c809709060014809838123aa00147e8926300ca001479d818b06be3c0c94e4f3b80ca00140a4814f1e06081403281cb000a143c7fa8f3b088e192c020869b01ea23da781c6ff11ea143c7fa87bf8c961a6a1c0d0131e0611e400291d5000a3f4404b8483000a0e041af8ffd03150e06032820723ba1924287900507021efc8034ffd813a026c01192a7000a143c7fe51dd80ca081c323850f2001447e1af82069fab14448c0868d1fa93c0e23c8097000a404c8ea84b51d8e3f440e5850f1e06111c7fa501791ea4972781c0ad00ca498c2878ff5007a3c0a809c4ab08f13f7628891810d1a405a7b9c64b040d3c0e77e88950dfe003c94e814917f70d7c0c54479800a2fec039924b223e029c05280450286492c002901317f601cc7ee8ee512723bdc88f80a500963bd40228ec1008e3b8c23c8efb10063fda23cc06b1ee6164c78184791de6065459a511f8472447a8bdc6490d353bf601e917a97f7404c7ee8efd248a4774944879d17f54a261268eef1dca3bcc1b38ef1033210b45be92f1170d47767ee92451dca3bbc0348efd23ba3bdc80980050496029c09b8ec11fee23cc322865d1dea00f426d91f1112a3c148f7878111c23c0a943c50f000949f6329917ca48b491477e527582ee05d46604efda0263f749258ee524ea492c7778efd04a23f74809920d1dee3b944748efe9dfb492c77d8fdd1dca404c0028efd24e93bfe3c58f029dfb3b947778eff1dee091c779819911d23c0c7fb868b1dfa14d455452778b0e4c1277ec2f925ae1c4477e5275966a05dc6054eff80ea46243858efea4d7012c32e84649fa3143c7e852698ba6185a931c6770d023ffa5fdcef31de210b47728eef06ce2fea88fd11f1df549661fb81aa9ef71e5c0544f778bfa06a2763c50f1d8d3dce01e867522f64acc23a4f71846201cc7e94f6f8a1e3dca7b5cf771ede3dc47bd8f6b0c9601941b25245800a47747ee9244a49748347ee8005248b143c0d88f72a00714442879002a46f1634448520d80ea464a8eec0751259476e11c86890d4d47562878ffe899f133c05c51d19b5e17728a4c4232291473e4028850a397136c8f851c38cb21a9a7eecfdd238300548ddc071030d46ce38b8ef0a23f1c5c1188ef09fbb01c40028fdd2326447c052824d2365447e03880a500e200147ee91bb2326447a8ddc0712326091c8d9cef30a1e3fb28d2c79b200d467603292e6a32f19dc10251898d1a11fa890d121087945ee26d91e6a2d7198c232514b8d461e1c3c987310c8544e60a488009fbb3f7494151378d061a9c3f5914ea23f447c0024fdd80e200147ee82310472464c88fcf3d0a1e3bc4808c7171df5402e066802c9fbb0e6403880051fba0944809900b2022493c89b819f0a1e3bc4216911ea26f143c771501187321e5c054850f0a624042805d1932015447e8068b86a02714b4002500d8fee02a2805c797200d3f76038800504963f7480481370606402c2878531201a40462de8b9b19b2067c1d08ee302de32b2807c5f307fa06b2805d193000a3f447ff8677201640369278ff8a0173b1c2de8fef1fea136c01e864b22c2479a804c07101413ff638890009ff317cc0d44ff78a1e143477f4fdd849601c48c9800501420be409b8fdd020e3ff424584851fee3fe27fec0051ffe12447fa8ff79fde16f423186030fd617bc30b4fef8b0e4c027eecfdd0916143c77d4fdd9dee14448014fd385923dd634782209e7b3f6c38b8ffe9df31e5c7f44ec98f1a02a249cc69508fd24b6343847e81eb03d440049278f46447a1c1d13f0705088e1178222924b017c93b4923891e4a1a48ec7a323a90d9633b8364921712cc996490980be4ca2480c3f1226d0486227812091ff016c97348f38d064cc2478c369261923ae02f932e91d301b495748e188924a2246fc06d262523760e491c091271e8c8ed47bd8f461ef20efc1c903bd078e0e481e288bf111c22f420983960822100c1cb040111d62248474840b072c10242038396080a3e9c7a50fa51f3e3d287ce8f731e8c3dc47bb8f461eea0a6c893029920ee449883a910723ac44148bd91d623a2459c8eb1179222e47588b2903f222c40f480591c22012452c8e111491ab648486ac9163242445848a9921222a2392c9230e4921ce4918872904f24b441347fb925a1fea456c92d1159221649c888490eb24e443a48db92022472410c9271041003e492800e8e4b242c39246ad91fe1ab2312c8f30c49236647886248b8f237c2e348d791b2171a46ac8db0b8d221646a85c6910723742e3482791ae171a1e6c88507991fee44183cc829b209c0a6400f8ff6003a402c805001d39c631c86d89b671a349394b2f80da4b3a495c45124d524660e89258921f115490648fd8c06498a477c453239511163d584449187113c8e7489f883e452a3e3c7ad0f8d0d3e0e8834e912f01fc8ce484780fe211a43fc68923851cc63d7873084df075413747db8f5a1f6a3efc7ad0fbd1f863d687e08443074c110421f83a6087a269c45309a507f60e881fc83f707440fd41f783a207da0fcc1d103f108760e9821c88c7113c2314469889e11a235cc7b10d711f163d587c48f871eac3e147c18f561f0223fc45108fd0c960eb83248abf11542af41f583a207d23e4c7ab0f91)))) (q (q (ReplayFast.packedGroup 6 0x192c86052458662478c8eed1b507550a6614c81f48eb71d6c87151d589ee43ea8dbc9151f9146ce3869102a34b1c3483951a38e1a3ffa8c4d10323071c5c87d517f8d12197c44d822103f605740fc50178cd607ea809cb0902ee2aa27f9c3f508763b1e1ec82a4901348cc3e944fb901240dc7b8910909f63ca47638ff2a02319ac0fc50078e1643ea763c809206e08c4763813d094e029a763c4fb1e5243ec4048ec69fdb0a4c0fc491583623ca2404c4fb1e52202425584bb110f3fac8714809910e20247b18915027a04dc87d8edd1fda42641238b3503223f243ea90c10a06401626d8c069fdb20247b18915026e221c0cf8fed047a407419881a707fa2dc27f6c8091ec6067c4438b34922b029c9609099110e20247b1824b047a440c80e867723c6193448a488789f63ca403288091ec6120c44390fb027a4b0484c8fed21820104802901d0cae0cc40f1883d0dfe029c12591030cee247c24382051f92438c15d88470d1a4422802c48309f63ca4024823d250614227f6c483110e43ec4048fed203a11bc33584f7260247f27f6c8091ec6120c44390fb027a4b0484c9295221a0cd427d8f2900ca00fc32a81e3107a1bfc7f691032007092c0534fed9fda247c0388fc89fff21248844ff38a2e438a443c8871fe63ff68818ff58f2e44427f9c4830916124487190c100ea4cb2443c48310123d8c27d8f290496091c11e910321324074245849123c600fc87190c1108201d47f68823021604dc76e80ad0a6e031a404c4fb1e52011c7f990e308a201d42559311014a04f409b824b0462091c11e90fb1dba440c81b9099203a0194326803b1012124486092370b0e44348fe8463066618bc44381e31fea3f22404cff321c601d402384ab014a091c84c824b22064c4409e90fb0e1644248c485a51f9206644044ff389f63ca47f980471ffe40dc7fe9311014e4b04038824b047a42641c98fc92206407446f864d10964684801848b090e43ec86092370b0e4434231833309ee078c01d8edca0070d9c0cc8b7c9fff01cc118809e9ffb12ec87d84fb1fef143c7944ff3827a3fae28790fa9fa346840f144ad80ea12b27b7c50f21c53b1e81b8f710a224422404c1730462091c04e9037072642641b38b7c89f704c40378feb049608c41239103206e426427d8f6f21823fcc4048491090e43ec87193111ec6464c44b859124e23f22404cff31ede43047f5823d203a092c8818ec71dba00ec3268247213204c47e88809008e43ec7b191e3108a468c8f884d50a913fce7b790c11fd6120c04d8fd09edf3fac11e901d0496440c32684fb048e42641189037026201bc7f984830942438c7b7806d040e23d41b38ef71f92008c1454ff58e02247a7f9c06f02623fb602580a09fd704c40378feb2182012c25a80a29fd704c47f580a7097e12ec881880921f5210e41588429fd704c403780a309063f427eec39907260d9c5f944fb8cde19dc27d90369fa304c4037809f0142092c1189103206e3b1c7e886771dba008c7b788f711ea45b477b8efd21c6129c87d4fd19d8e3b7411890370cee3f4487d8efd22da23dc7b74fd58b1205c27e8c1311d8e3b74118823d203a00ec326903700de028425390e300da3f54007828b1f913dce1b38f729d8f3f4476390fa9fab192c80b4fd1827a01bc9134f7589ee153a7b7c23d203a193434d4ec780de3b1a77dcbfb20e53b1e38b90730e1644245fdc2cd25bd20260248047008a40747b18edd1dfa2274385871710124424888907323c60b340989099048e3b1a284c1b11f91140e28185cd0a1105ee37f8ef7165e008c5fd400f8d0201b40e584490dfe47bc77b8b2f08ea02ac0bd800e9def1a040368ee58dfe4ba410245838c963b922bec2d10d1e461a23cc2d11ee90e062c1857c851f1cec32140638702018c23c8005097e3bec1478f7123650a3e1c0800520263fdc77b40b1851e1acc0584f6b904e239279ec14f236d3cee38b870b1fc53c0e34982209dff09b4321415982b200b21c0d28707013bd62c684689ddf18c436b438188f20e047774ef38d6e02c6058826e8703001438b83809ddf12ac25f8ffe8703018c0398381000a018c77780731fa6404c8014eef80e608c41c0d17f1fb5018e1c0800508f2018c77884bf20211aa634192d687030014287806308f2001425f84ab1e790696155830880c711e425f806308f2001480986a91dde3bec77b9263034a12d477a848307013b969a38efc9d8310941f143818c964d1c77e8ec124ba23d437f91ef08ea0e040388ee5123e164c77f8ef29e0323dc92e46a9a026018c23c8005096a3f44287926309063ffc7fa86a9234a3fb2763c43906191aa6325869b11ee23d48b686a91dfa01c41c08ec69dc745443bb4d598be21f02417c6630dad1aa603286ff123e3dba22ec069123d0e06022882e812f1a348c0406388f21a9423c8005012e018c23c8005095646cc38b850f1fb5018e23c800500c6025e77d850f1ffe3bec04b8fdc80c70e0412384790906018c7778ef300d20d9c10386490c963c0494a8ef480c70e0423c800500c63f4404b8fd480c712d403182471fd6192c04b84830d523fcc28791831fd9018e031848306ce143c2558f731fe90e061238479012e120c1c08d591dca3bbc77d8ef30cee12ac77b81a5096a3bd43258365040e0d7c0c5814f08ba) (ReplayFast.packedGroup 6 0x43ea111c223005e0144027804d2182407421c8f629fef064c0464439801e3adc0308439250a4d2a21ccff522064424888870d20e6192c42888451dca237484c827108720c3c185822f0556465c81b4223a2123fdc1115161a2123fd488186710526089c0fc86450d353fde0078eb71fee43ec9619109001e3adc0308ff5220619c4962851308ea3fdc87d80bb1c6245847b1819d011a205c8b691a12566430427b924304e2100446e81ab203a17e43358468a2c344247fa91030ce2003c75b8061258a11d42898ff721f602ec71892cf246e43043259161256548de2579236a567192c95952cfa212003c75b80611fea440c33892c50a2611d47fb8ff52206443432490fb017638c496788f722da4acc86084f7095e4b462c388c2a59f3fd4881910d0c924424966c6710d354b167fb90fb015e003c75b8061114e207c962808b011a04940d18197033a07040e1907321323f247b18077029e444430a8439149a294401652c5801e3adc961c035006e407486092bf8cd612bc09052bd847649b484c52b580aa48da090c05102414ace8be91f10bce4ac62a992af89ce22c446a51cba396430259cc591230119ee33d8b38a557090c32f92a9868e07ea94cc33325314a9e0078eb70116021c0cd81a11f923d8c97592c921c61224860529f80fe4662426c6871099483e33d8031021a483a94cc65503c54a361988be0a397195c8e546b9899a1ae2944d1b5074d210e4218162a36346c40ef526d801e068c75b526386ce2fb2924c65d2181483e15d8fff8116483c1024ff78a1a442248ac00f02363ada426c4a5125513ee9758fc8898f4924886445b8d0e1a9a1bcc00f1d6e066c0c99099068e3d8a197d09905831e648884299801e065c75b42238a2e3ca20e4c1c9052607e437086270c520cf411182c10036087c137837907c507261a28298801f003c02281c921c601d425580a1027204ac87d8fff1e51072600780450392426419786750d02440c81b84bf049a0d8e03980a4865f003c0e49099065e440c944926c865f003c02281c9213213ec8398363003601cc03790371e52467442591a10e2e43ec25d8139014e090480e832f090e430427b846301d6161c1388f63007e2372197c4fb20e6116c1b18073206e01bc794832f23390d8e0078045098e4a24050400f8392426427d90731dba21347e489150482093411a901d220640dc13b803b0cee01a446e883d0dfe4b1c794806f06c6120c255809d001e438a1b1c9150392426411a903709f641cc4268fc900d2093488186770482407476e803b04ee237441e86ff258e3ca4037820505561c5c87d813306c6028248ac84d1f923fdc87d84bb122a029a8c4c79d22053fde27d90731fee462405284bf24c5462676e84fb20e6012c02490c1203a0a8c13b928c9fef01d40378ff721c5213627d9073109a12ec25f9188909b3b7442687d5218200f427d9073014e4a0c0858049203a0a8c13b865722fe2104411928d21f604cc7949297815a0312946c52109b6140c5e0484d8392426427d90730482093411a901d220640dc326867722fe20f437f919d1e52460c25d8133109a482644b90e2a2ff00ec13b81e0839307247fe4fd18f264432772c0410662078a426c06d00e213ec83980a1002600bc0248045203a3b7413b81e11dca20f23ebc06906ce4a720e4c4fb20e6072487180750956468a3adc5a52419116e325864921824a5488641c9839240dc22d90c1096a1d6c24590fb0fae444430a854c8faf12d4036867709f641cc719810b026604e47948edd055e4b1c216884d10da145c0d882ef22123f2488882770c2a40742a3866b09d613cc90485a10bba1f5c303475b88b6430494a910d0c92072481b806d0cee13ec839869b040e23d41b386ff1f924674102807105163ca4155932688b7072481b806d0cee38c4325848724ba081c1b38fc908b601c4145814f1ec507267fa91030392131e25d90fb09f61c5c83941c99fea440c8bf8e31251a08ac80e81c90c9a3f441998331221a3d8c94a80470b1243040b880430292053c7e4875b088e19d4243806b24ba23dc47a916d100247bc8f8917d098e11d42f385530ae64a3e46288d69fa33fd4881928d0456407432680731fa24a5c7b14fd1a51a08ac27d90731fea440c7e8917f00e602848c1901d09f641cc09c8edd054609dc0cf8b44a51b3fd4881917f00e64c947b1928d1fa20292946c3350662443480e80490cd207ea7e8c04b009243047e8901ca2ff45fc946879322054a368bf929521820c9c03983991fa24074024822b2519463e21683aa9fa3192c0398f011fa2463a8bfc32700e60e64886917f203a0d6432a928f0472440c7e89297a52e463e8c790e2a52f01cc80e928f0472440c7e89311008e38cc78090c10b0e118c94b848b21f604cc2a184eb09e63ca42de85a10a114a5e92e88f72342078c01d92891db93c0602184871e02078a7e8c483095612d487190c124ba010c7e888f6a51f011c992809f095612fc871928f220545fe03983991c660124115917f22064a3694690e3013e0294947c483097612d487d90c10b063b740958ff6a51b08ac024807309561a54987928304420c642118390a517189c8c85289825604e47f58f28a2ff0914024807322fd4a1e32f81f8a4c71c5c8814f01a3423c027ffc5111ffd24560998914a497)) (q (ReplayFast.packedGroup 6 0x72481b84fb220619dc7b1800f1d6e0b0484c81a100663ca402d8815250a1bfc47d891f1f924ba449190e2a5d3088c346807f26761a6a27dc4fb21f64b9c8398f63001e3adc160909900663ca49538817102a468437f92e905564582953c00f1d6e016c08992a6a2c3072481b800f1d6e3ca402d916104094b9e7b1800f1d6e0b0484c81a1039240dc0198f2900b6045415792e7010e440c40a86ff258e4586100868106ce438c7e484a5253d13ee0078eb71ec600cc0e4903705824264794805b0342045c04388150dfe458488192ef20e60abc96382010d020d9c27d90e2a5df0b0484c81c9206e003c75b8f6300663ca402d81a1022e021c40a86ff102e46848b0910325d20aac10083671f92143c97590e2a5d30c34185823f04e2078480e5161801e3adc7b18033039240dc16090991e52016c0d08117010e4a1447d8677092e1a6a160c2c11ec53dd69728f288583003c75b8f2902260b02284c4af1ee90b06160910325ce41cc0e490370cee003c75b80331e52016c284808b250a23ec3df90c10d3619143268649203a443402b9160908719ac4214509801e3adc1118497091e43ec871868d108e1422973c1c9206e003c75b80331e52016c1118115233a214494280870116064c24b848f1f9243ec871868d108d4b9600781131d6d3ff602992aa839307247fe472b8e560c9296ad2991fa13dbe24f8f6ea59f206c8d692d4a59b4b5484c52c5898e3b9480e524ba2da003c75b8031098e20841ba81f6898f19143358669098e4302907c2230d1e003c9078eb6a357014c334835103f50726111868f2496438c04091ab0392460c83952c391961652959c05108c5468e8d18717093643ea93bc49d24ed492e92590c1001e3ca40e4850f21f612bc88886150a8e153427b813ea49719d40078eb7091e07248398f29022a016c71880370c96022c40b88150a1e14548b691ef21f647c423a84d5256602ec8888615027e152a924c649006644260d089229fd719348bf48038cd6015c234432f816623ba0e4c22305921a3c79491092206200c1198011010201f410f90e3246e072440d91ad24921bf408386b7084a0cbc1af8fc9001e3adc1cc819b07220ea41e88319085207ec183830d054e04ec7f55249a5fe088a91bc00f1d6e120c24492490d4d4426111868f1e52003c75b91090392483e241848f266a438a0e4c00f1d6e016c8df8edd0392407401a92c48393088c164868f001e3adc71982270526013c11081f9039201f433590991f9243040cd91a5806e0232884c22305921a3c7199109203a089c110821f0022041c37e84250c521adc0fc81fb05224852884c2230d1e19342c090e30ce3020433850078bba054c2af4671a30216d48c84581a50a23ec0078eb70873123c92e42238ce216047e491091fea440c0078eb7200e003c75b82231dba10e447d9285234919c688484391fea440c338901d0c9a4b328dfc03100b64d8a338c43922123fd48818671237e4a1447d920f0f7e430290cc14f068e05c2907d1091fea440c38590fb237e4a1447d84390ce219ac02b84af260a16148bd910ca41308a49a451bf8b023f248848ff52206003c75b91bf200f017c030903721c6401c34a8846a37f10e40078eb704463b748d2c0310b3f046c04545818872003c75b82231dba00c402e858122123fd4881859f200d458611d834903f5167e7fa910322121c342cf9072922b1614421c0572609167e40a86ff001e3adc02e843904463b7488488431e52145c90790e3206e167c8df4843902e45b409a88430c2a4442421cff52206153442184af2495210e21c800f1d6e088c76e80310a96153426a84af23e243022c0c197011910e67fa910310863f2421c901d0c9a160221cc00f1d6e210c7e4805d04463b742418ff52206125c87d848f21c612548608915006238cc335846f00ae13ac27993050872161c7b18193010e464c40a86ff0b3d210e7fa9103001e3adc24b90fb091e48222c0c2231dba003c75b8915006201742c08197010d16060078eb71fea440c24a90c1091e438c24b90fb0906088c76e80311c66205c40a91a10dfe078c2cf88430b0210e427591910c4e18c490c458189e6160423088c30cce3d8c19b910c8b3f3fd48819109010201ec2cf4843801e3adc7fa9103091e438c24191928b3f40dc9618f288873167c2cd85dc84473fd4881800f1d6e088c2418497091e125487d90e32182014427b843908de118c32286270cce40742b08587108e443401a8f631f920cdc0c9814b1086078a111cff5220644248d2800f1d6e088c02d8f2900be40dc02c82c725bd088e1118ff52206458480e864d246e4424338800f1d6e4aec04642239fea440c8b0901d0c9a44243388223259e4aee94292ba8447088c871800f1d6e017402f8fc9206e15fe2d2857ea59f48dc0078eb7259e022a970c12520e54b3e0078eb7259e4b6e09390faa59f088c871800f1d6e065c44b8fc8a367003c0ce8eb6a2c344247fa910322c23ca48d9812f200d46ce11190e322c24ce47945161a366458483951b3a2123fd48d95161801e3adc02d923722c24b16089808aa2c3003c75b805b009e3fd48819109102a4a1437f88fb22c240dc961c2bb232d48de8848ff52206088c871800f1d6e00dc8608035203a19ac803843989360482111d1090446145c2868f29025e) (q (ReplayFast.packedGroup 6 0x440c00881fb0c8a15ae33590c10a1700dc4914261801e3adc24786810892017c0e580c701da088c3718e31064e0d1c1a48f63221a00cc0468817102a20a440086ff02c6081438b856b04c2142c15f88690b8d13ee0078eb7018e01ec87183792206123c11181df206e1a0403b8fc900be11e44288b2f09f6023c40a91ef02fa11d230cd16d00be072c01b864b100245f48f884cb0bce147440788d489f7088c06381df206e01ec8718681001e3adc02f83792206123c23c8851040a0aac085810488f3003c75b9285011a00dc01890c1257e3b72215c223018e077c81b8fc9001e3adc84c839303360d9c59843798446031c0ef903700f6438c03b8fc90022197c0fd832706f21e7484c88df06ce47820efc07908f1072694288fb01eb19dc34d40c783be003c75b8f2900b6031c86080371eea022c94288fb039203d43df910281eb1e7407a41c981ea072481b8677231103d60ef800f1d6e3ca402d80c7218200dc7ba808b102a1bfc0e4903701ea0d7c1c9929d165e4b1207ac0f5236d0eae93f8204869f164493940f581ea053c0ef800f1d6e3ca402d80c7218200dc7ba808b102a47bc0e49037030a062403f859121c61a0423a42b981f22a820efc00f1d6e031c86084952206122487192eb236d031e07a81c9206e003c75b8f2900b638c40638edd2592161c88181df203a00d415c92e50116120c24b91d511850ae632680350cee016c40b881523421bfc46e81e311fe465c94e831307da0ad415c82819102215414341df81ea01542c380c71dba3ca4335880324ee13dc44340c783be440c07a80550502072481b8677001e3adc794810d015a016c1118587260a118c313862909aa031c4258341a43e0812063c00f1d6e00c441080c68503003c75b81df22063ca424191bf250a23ec14042c18c664c62140c1c9206e19dc07a80550d3619143268649203a44341a8858d03fa445c40141dfa59203d60e49037001e3adc794805b1ec600cc16090990342077c085808701ea3f249738f29001e3adc02d8f6300660b0484c81a103be042c043881710520a0488183412182003c75b81a100663f442b6833502c90d060e49037001e3adc16090991ec600cc794805b0342077c0858087102a1bfc96390730502440c94e881723420d0496a901c868319741118683047e18643538f6f21f50a060e49037058242640078eb71e52016c7b180330342077c0858087102a1bfc94e92c720e6206c8d688172342478c80e84fb2182015c335861921f60a041d5832722c207f2140c00f1d6e3ca47b182c12132072481b81df00b600cc0d0810b010e205437f929d258e41cc40b91a123c6407427d90c10c3243ec24b866b00ae0d8410282b9056a0aac94288fb04461b8c7198e310d3619248889161221a07f41a78341103202ec77983e308561f641e688810ff6216c494893b05021edc3e9874518dd20667948f63058242640e49037001e3adc0ef805b006606840858087102a1bfc94e92c720e6205c8d091e3203a13ec86081410c3319ac02b800f1d6e00cc02d81a10216021c40d91ad102e20a4410813b1dba02b406280c704e2135430c8469073621b227dc00f1d6e0b0484c8f6300663ca402d81a103be042c043928511f64a5a0efcf63001e3adc16090990342072481b80331e52016c27d842903be46c487d8117010e205c40a916d0dfe4ba4963820520e60aac18489152206095495390c11dfa206476e4915801e3adc019805b0342045c043881b235a08fc48a901ca5d33ca40078eb700b6072481b8f6300660b0484c81a1236243ec08b808701ea3f24973c681258b19dc87192eb220503d640a86ff102e072c3eb83670296188407a8200a54f003c75b8f6300660b0484c8f2900b606848d890fb022e021c40d91ad102e46840ef84fb0852478c30c901ca363003c75b8f2902264b9c8398f6303be13ec214800f1d6e0b0484c81a1039240dc0198f2900b6021c40d9285235a23ec8d8901d0c3243041d58327066a443433481f7047e440c33b9297892a1efa30cc0570c3224628d8c81b235a003c75b81a1122b0cc41d5486d8ac2059240cc817234245b40078eb700662064322865f258a12548814819809e206c8d68429001e3adc0d081fd0c330c9c1d541df89f63d8c0078eb7058242640d080331e52016c13883f5103243ec973907325ca021c40b91a103be186480e481984e213ec2148f63001e3adc16090990342072481b80331e52016c08b8087103221b448a9073055e0bba48acf63001e3adc01982c1213209c4794805b0342045c04388172342077c80e84fb07ea186614981a689f73d8c0078eb7058242640d081c9206e00cc794805b09f6186448a90fb022e021c40b881523421bfc963820520e60aac185827122c2077c80e5161801e3adc7b1803305824264794805b0342045c0438817104209c414992971db9245627d86191ec6003c75b82c1213206840e4903700663ca402d92e720e624540468925102e0aac41091a1061609c40ef901d05263b74056810d0189077e19881de922b4b9c8398f6309f619140078eb7058242640198f290446120c48a91030d064a9c3538817102a08fc8d086ff203a458419882ab2361245624186450c96193432490c1203a245488644fb9ec6003c75b82c1213206840198f2900b613ec089808689f7) (ReplayFast.packedGroup 6 0x407488182230d1a031c03d85671c66126c8d1907322220b3437e920b0d6a089440185fd0a090de6063807b04462fec83991030ace0dd638b880084fb05441924261a206003c75b8675091e09840178037006600c48608f631dba0de48818675001e3adc2478261005e00dc86080331ec600c476e847908ea052c80e88f511f61bfc942827d06e911e60078eb72206123c33a88a511f60de60a5901d0cd6440c8bd910d06a216341bc880287474a1447d917a86f303a40fe437588f24b6c047429980f215f2130c14b203a003c75b9103091e098440a91ef0cea1bfc23a827d103646b400480c704460a6481b80790afa089c114835f259a41ca14cd1030cea003c75b848f02964074130881523de11d414c86ff02fa2cba14cc0c7220619d40078eb7091e052c80e8261102a47bc23a85911f921bfc14c9037165e0d7c8cb82ab031f01dc993818e8533031c03b814b203a003c75b9103091e098440a86ff0cea47bc23a827d250a23ec40d91ad102e208400482230afa0b44113822920e642640a5901d001e3adc881848f0cea45ec886866906be031c03b842d07460c9c09282991dba02bc08442998212004c055837503f909f62c8814b203a00240078eb704fa0a647e48379045213ea1bcd037165e0d7c8d78378853300240078eb7033605e484c8b2f045240da13ec0c700f201dc81b8fc902f22cba130c00f1d6e022c04692e1257a00220a5d1030012031c07682230dc6003c75b8e3103b200d413090e300c2123c13e8079206e094c16f814b053202320a5c64d006a205c40a91a10dfe23740f1919707da09740a54299818e01dc14c8fc884fb003c75b910304c2438c247867500c200d4063856b1dba167c2c0903704fa20f442286ff23de4a145978475079a022c2c88179021605ec7e44581801e3adc030848f0b3e41cc004822f213216043ecc1a30799160632685808b3f00d408e883f1fd515ae00781d9220600240638223015e2fec839825305a2040c09791828953031c03d82230d1a460424f8223018e159c0078eb700ba1f6404544a5818e01ec111868d2302003c75b819b093f16947e443cd8236023a130c0c7044601ec130427da206003c75b803511ba09d413e864d03c6088c06380ed0dc638c402f814b10a24a142cf414b8cee017c8cb83cd2539002606380ed04461b8c0078eb71c62077c81b805f0012407401a814b0ad601ec414808b102e20548d086ff106212a483992df1dba127c88186770c9a23748cb929d03c609f413a83cd8626104415f88650799127e11180c70ad620c403d84a920e64b7c76e814b001e3adc0ef903700be002480e80351052022c40b916d0ace129424f91cb21f512a60a5800f1d6e088c06381df206e017c004901d006a20a40458817234215ac2b384a91dba45fc7f586572206127c86044a99062088c063856b00f6159c0578103025e43ec38b84a89063052c0078eb70446031c0ef903700be002480e80351052022c40a86ff0ad6159c1559197095312a488148298446031c2b585670fb31f64400c4a321f51f66063807b0446003c75b811f02523bec76e456b8fb2003c75b8009203a00d4400883d03c209c4414810b044615ac06348019052042c8718223018e077c81b8681001e3adc02f88009053438c3ec8223018e077c81b86810296003c75b8009203a00d402f80ed0dc638c40458817102a468437f81e103c62cbc102881987da0c4c208825d0ff6218c17182be90031bfc10282ab02091f66004901d0c9a440c32a8fd08c33180c3ef456b85d641cc16683088297031c111800f1d6e120c2b390e3091e052c881456780f621220a5c2230d0648da004c223001e3adc0a5800909062124871848f22061a0c32f86a68013052c111800921c6098634688490b6a4602004c26100124622215c04f028d09860078eb704c23d8c0198223018e077c81b8681029642640d0892505564c9c11180c703be40dc340800f1d6e017c1308f63006642640d0808d102a47bc23a85910dfe2cbc1af842b0296062a263c56d24f9098600491030446052c0078eb7018e077c81b805f00a64aac84c842b029e098440a926d0ace0232130c14f0446031c0ef90370d02003c75b805f0dfe47bc597883108e900260078eb704c21f640048f6300a646ac1a3910d03f619242b540098fb2098411180c703be40dc3408449001e3adc02f8033011a205c40a86ff23de081423a82ab00120d248868649124500260078eb7006645b4263814b0446031c0ef903701da1b8c71881fb0026015c027810321823b74085864b22fa3bf49258553001218623ecc2610446031c0ef90370d02052c0078eb700be10ac3ec8f6300660234492881505561bfc8f78b2f08ea0d7c2c891330212031a3ecc14b018e003c75b91ab029e443432489230acf00dc01890c11dba02bc8d34261801e3adc13084fb83464262130c00f1d6e09841a3819d1ec5098614c8fc904c20de68d98f6284c3052c0078eb70446031c0ef903700be014c0a781fb0c8a0a2a0a5c00f1d6e031c03b8fc9032e031c03b807b21c6003c75b83792206123c215822303be40dc3408fc900be13ec87d87d9068e3d8c019808d102a1bfc102814b165e10440078eb7091e017c1a38f630066023440b88290692443419381630ace09823ecc00f1d6e031c03d90e306f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1eea585c25d05011cb60a9872d0abd2c26171901c8e5f1cbc13e4af182fa1f4c573d125036520c63f79320850b2c1c14287f30fee1fb44184ad9910221541414ac987e2179455dc6c51553106c936483187ee20c45a58b9d17362e7c59a83f10bca1b140de841b077e1eec55489290606448c21d87d1083e1bac5af483187ee06d40dc8b0b18ae33f467f8c0d07e21b1420d83bf060610ec20f8c8d0dd61f4449d9169224e4b9c3dd80bb0bbe06b2142c3f7160e3d8c5be81b5037220c45648abb16162bc41df85f3090216cc20980a9087e02ec67c8b0905be0bdc1eb842115b22c3c12e86eb0eae1f4c49d916925ce0a1448083ed03b22c34573874506a92b261fb8f6311a221245f68bcf082605d412e82e301f21bb4989483187ee3d8c6228c571592104c0ba848111a20384616883118a94c6620b883181f21bb4262852710614c5e1dd843e99f31aec36286c722de2c340708cf896fb2c1c5be8b9b037a2aa459a8849877e21225bec3f71ec62df42098b4b0b662e640be8b35077e02a421f82df06060bdc2108aa916be2e7c077825d0dd64c4e98982bea62b1bb415f531383664c3641c8866a6130fdc7b1530787ee056c0d3530384160b5297ec41522b14be61fb843ea5e319a433287c8a5df03848b352e987f21fcc46852e784ba0b8c14352e58d9217ac3de52e1880a45ba96dc5eb11254aae1f48871111e10bc1e483c7050e0cec439885890e345a443892aaa5ab22f4967c5310c154b360ad8570a58b131427352bd8c02185a955c28707960cea953c7f112294a263308090a4fb103c8d8526d8f7648269048928a49723142b947b9928222f4881459f87de1cdc3dc45998b3e166291bc3b3087548d62a9920ea46324a490fd1232415483e2b988c1098a22128f0c0db23c1482e20d9158a413448c8ac51e1819e00b28eac2ff03ca093a8e5c5d30a0946de3319304a367220c499480b885e202c3dd51b18dd23ef28d3c7bb0b1a138a8d1c75706e2462691887cea2af13142714937926e1c6275bc3ef1d6e1ee27e4c5f303552c1e7e48b07170e455c7bf4cc38802330a8c1d1230fa1455e2008fc9160e330c8ab516181fa0b4a8acc6e90fa1455e5c381bf173544b633281faa2531084301843f0efe1f7a88dd1290f69444621083f50fd21104886d15d0bfe0a5c8b751038a72182a87dc1e506a9221e1fa82f3110d438e06f915ca183131428e509980f200b280ec6eb1f793f261fa8b071f920c0455481bd1736445c24085f3052e1fdc5548b950a7645bc5ce86c30a9243f27e4cb0707ea3f245cd81bd155215ac06f91170bf217fc5ca8b97173a1b0c80e8fd1173d40761fa841b0dd21f4449d912723e61cdc5b883bb08760f648a08b349f932c1c7e44927924e1f427e4c7f701520efc59a4e33926632b645e860a960f06dc0dc8401160e32b47e44cfb84822002656d117195a38cc67b4cada03a32b4661c5f30ad532b62b580df0bbe17e42ff81a719f633f40ad86c3195a106c180843b113e10746468cc30dd605d43e88941107241ce07c81b2995b0e641da83bb198632b418983ef206f1cdc75b87ba9f933f242f98cd8a03b0c047198cff1fa31084771c7ed088138ce06f8480960f10040dc81b7036a2c2c57e9117222a3b8c5838e3305be0a5c1798ad91fa22c3c21087ef0fbe404e3c5843e9fa3105c2f986eb0fee185c8b78521161a1b0c7ded1590fa138ce0da81b91616445420085f30176445c0db8afd1dc638cc587841b160e152426286e90a4e185c3fa87d1161a24ec2f586c3115a139a771c6030c02404c7e88ff503122c245878af10eae2c1c2a486e90a4e3ef47dd868b1dc53fd620e83b508753f465878b0705e6041c2a486e9020a2b6429380f91e3d3f26200856b1efe2e1c0da8afc9eff06ec0db8aa89eeb49841414f6f8f4a1d5c18988089ec710741da843e9e530fe44684efb8d2249ca45dc8bb0a313bce2628e5c9dbb45bc35d84e6906320c428e4eb7a2ae0cea739d27b250539763e888bb0a3938ce21087ef08812fee3fb8bfa9c6305bc0d54bfb877602a248fd14d0f71222e4458940922b1d143e248ff918a15ba46ec7430f89234617d8887883e1102436c5f324b121963ab87ce90930c0c054483f86061fdc91a4837a29e4cca418c837036520a6344821e904321a445f4801809202922cfc8d11281163644589328b03134c2ee457d926222c4273456b81be06b227dc29f095309a436b44a5883a0eb488d41f580a607d224fc20b05a507de32f81f6890317cc8b244798be606b21bcc07f23250dd61ba837900da01ac72e437986ea39cc0348e6286eb017402f80611efd098632b917e844b197c111c04903f1063e94c8333251100267fa8008829716440c740c780ee44b2007c6810409002600480c70446003c75b910302964074112805d00be01847e4903721c648241688227241e11ec84c907306be1294240810b259e023a112c26121c6440c11180c70ace0dd40a5901d04c2438c88182230d1a031c03d933b001e3adc1128f63006612a440a86ff2302002411d8227213240dc48f849e844b098487182230d1a031c03d933b001e3adc1bc8edd0062089494284a8844b440c11290c10c96098487182230d1a031c03d933b0ace052c80e800911f61a6c33b9037044e0dd61ba9072844b098487183790296) (ReplayFast.packedGroup 6 0x103c37582e51f794f1626285e70b8d4f0e3a287c2a1330b5416c80af21314f062fe81aca77f01cc11880a2a77b012411e8c44a777020424e85a312714ee6330933a972f154c5cb8596a76f00d432689228e570544395519780be465a77ac0551de94ed603891aea7671abc9d8c68d0df14ebe19b81e2a75b08ec1ab53ab86ce081a9d4c4f50dad4e9e07186d688f70e4423d43418d0201b437f8340a74b010c32b81e0a43b008490e4ee58cae3b929d1c19d011d4e8632591f0a5db126c976539f89364e7627a846ea72f013c9cb539b80ae31129ccc10902814e560268140a6571e549ca4807900e4caa9cbc665053a07e222dc65908b54e563cd87c4a727122c1424c45852a31129c8c79d06ad4e3e24a8284a71b1224142538b8272011405153898336023a9c3c5b910054e1602f808aa7070044084537b80f204228d9c0430cae4dec13044b18cc6012c25891b2a703011c9bfc4bb01494df63f98440a6f7458c8f853798c5a18ec36d53778d12470a9bac76d072122d60af88b4a6e7121c142533f8e761f125b8c1a106622dc256bc05f267e19ea563cad705ca0b8c5634ad795860ba456b51e5a3ca03225cdc05317354dc62c89350a6d71a0c37c535b89460a129a8c06108e94cee3579212a5db198c8d952bb8c621b6a93ac6730d3507c60f8829e87470e8c045524b89760a128ffc663095e46ce27a846494170da450550cb80ba022a855c05d0326021a088c0ad022203227bfc4e1092a47c276ec6150a8d33768f88cd79236022a435d1a110d5335602e819325d9334e2d18390994f4aec0454c4b8f621ad42ee4b9da2ba013499a4b9b86a24da25ccc44f08a613fa3a5c5e325891cfe39f874b0c852e5e28d8b4b901e233a583c667256a4c1407381ae95fb42ac75084892195217e0df899e8ba7124c2488eb28ae742d474b8497217915962fc8572850b0a149b58b9b0b6e15922b9c7f10e86487a2b2c85f036e0a142e99335173a3dfc9b58b9b1ff203845ca8b0716960fa45cb85f303560ff45b8873725ca24c445889290d9217ac3d180bb15fa15942b94afd90be06dc14285d3266a2e747bf936b17363fe40708b95160e2d2c1f48b970be606ac1fe8b710e6e2e6497245d390be06dc5cb8f7f050a4dac5cd85d315fa2e54070915d08f22e741fe85e916e2167c5ccc9292246217c0db840d050a4dac5cd87eb22b22e7a57ec5d315fa2c1c42f81b70d8e2d2a57ec28526d62e6c42f81b7160e2d2c174852724fa1fac5cf45d382b6217c0db8b971efe0a149b58b9b0ba615ce42f81b7050a4dac5cd85f3172a13142f38b0716960fa42d98b990aa615cc29086c711262e7490f8edd0e66492c45748938f464d422b9c5e70be6185c3018b9f0f4a220c4428933118215cc399921f11262e722e9c5f30a86038430b85d30a0a140402a91b690bf0a145c3936b173606d457e885f19a62c1c62585b319ae038423c83fd194e3fe40ad83e522ba336c3628cd5116b17a439b87bd23fe44f242fc285160e4dac5cd85f32366217c66e88b5243e49d466ac5b719a949d66258cdb0bd613143d285b319ae154c9ad48b5850a217c5838c4b26d62e6c3f888b49903024c17c8144916b337420d8cdb0bd64824449485f850a4dac5cd87eb050a4dac5cd860309aa46cc5838c4b0be6185c29086c7243e336c36e87a307e217ac42f8479079e0ff43ef8ca7170e1da43b3835d0f1632ec93a839d1f39217e36384c50f5a135405d84e7115622d4442885f0aa24b9c2ee8c81065e4cea90fc4050f89483e90f88aaa3670a148d983fd26d62e6c2f98e3119aa2e1c0da8afd08f2038466985e70356056c3998b0718961d1466d83f125ca24bc462913d26e146ce3998285170e06d457e8b0718964dac5cd8ca7241e16dc66a91b326e316cc66b51b38a86334c262852107da057c2a985e70ae646cc4638cdb11623b72907c733050a2e1c0da8afd26d62e6c2d98cd726e2336c8ae93350e864cdc070815b19aa337466985530f4a179c9075371850a4dac5cd85b319ae2c1c6258ca70e662e1c36291e9125e23142db8cd502be17a489e536f85c64db6375906e95cf106c573536b837206fc5c34b9b99b206dc5cd52e18bfe4b8299ac5ff266945861e983cf041a45829b4c66903f94d9e21393658ece18143ef42db8a724d8a16bc2db07b20b5a9b1c5e31c66224a2b2c4c5110a15942745361817605028d9c7a30a86334c97284c523654d7e2a98884a6bb082c1c9535ba366224a9a9c5e709cd4d468d987baa69f082c05e82d49dbb17cc202915d0fe202ec76e534d8d8a0ba493e534b8cbe07f29a4c2e9268b1b1c9a1c52724f94d0630187eb2677109c3f0533981c2457299bc5f10c061f9c30b5335880a06aa997c405265e4572998c93d0f9d4cbe27c8444835303840d44b0f8be22c3a996c41f06114ca63f9843ea62b105c12e80ef25ce21544309314a2531fbc1fc85f122521f12993c3f10d8a4c8620d80f10a6a249a98fc3f922dd44c620d913095e3106c3ab8af0857f097407c82bea6373f040d88f22a627492c497526d8dd61f4620d87d0a24b0ca4440501b88421fa421f4cff8662406a493c6e9124d33e620f82fb0875315e29c8fbc985b1b1c6164c458cca07e2616c53916112df620b825d0dda13145afc0f910430afc410851c961f1fd48b74b0d8bd6)) (q (ReplayFast.packedGroup 6 0xefca54490587f21e94054843f05be101c20e841f2306241490f92e10f52457435d923f0176513c3a294aaa89f09741f683130501048e091944f037633c2a27c1bb289e048c88b8ce1083614ec07894b0a89f048c0dd944f08365162a58c6e91de5516662886c52889048ea2c8123110e445c8c1901d036a2e9280ec6c3203952be20f92f8a95b24ec936546584ba3dba091d23f28b2048c1da8905247e5194a2c51a382fa468aa55c1b516ed52a60da8b3c82470fc41fb843f0152107c16f8123230551660da8bb4a30706d45b34905836a2e02481d4591209048e37586c52306215448192e702461c6a9f0c40127c14cb60ca8fca91134cb421f427587da09d419983291111529e05d915c8bef10742fb54a587f20f2aa51c3e7067552860e5933d0405527e446949da2464eb2a4dc3eb0f75515ea2b941ea3f71a448fd54998826106c668549784ba0fb43fd5495876e4942a49c013004605c2a48c1070d2d523e99a8b9d02e10ece20e83b3087d523689387b7065b45a43fd832d050551de8ad86af28ed522e1df843ea7d34fa468486c718d54fa636193e8a67f100c99f548988060f8aa43c29f0d5e521633286d681ff009400f80fea907008c00e810286e30e741b854818fda3d8aa35c3f505fa10843f6946aa8ff0c841c743238f5e0c8c1f1547d8c6e18f437c4eb78e6e17a40af8eb6a46f107491b547b87de2c3246ec1d103a609422fbc3b508790f2e2fb88dc857b0f2c18882bca8f31ba43768c9aa8ef189c37d547582f2468aa39c31f0721473e22491cea81b0edc1c746d18bf61b443a087c0888b1094a06428f8bf611143e286cb0da20a3aa38c6870c851476376851ca8df0f441c8546da24649b2a35c3bf0879473e03691cf001d519ea33849ea24310743f68769224151a60ff80ed05a5519e1ee92509edf10443758f6e857b0e3c0ff82bca8cb105436282eb2889468e20a91a29113222449a87b6a8c7197c0fd54618cbe0a8a80bc057202d517e00a801d013d24561ff891486970ffc1a5843ea6530ffc1dd9328a75b103c8ac435ba75a0d6a9e8c6f527a1517632681e2a8b70fa41435459a2d20a1aa2bc01b002203aaa2ac045277d17d62fa85070bae163aa29c783071d503ea078c02a8a309ac06a84cea89f0bb41758c50a89b07540e982d4a89749843db54498cca1b62a23c3190e8e1cf410c52d38f624b4aa22c6e90a6a3ef2a21c6310db1058e3d78162a8830b64169868f11350d2e1a5921ea87f1d143f2921ea87b156c2ee543b8dd638b2a1cca6f14e600b22ccc75710ca154c0bc8598a86f0d4c3348356a86b01fc0c547bd87e20a1c93087bca867056c99a543186aa0f8c0ec825b050550be1aa866527d5461e128825900e6461a963c66522b5460e20c9182a4ef0fc493b9261258d500e0698297280600b21a5c34b2669407629d82e708324072a16c06f00e60b4aa15c6350c761be2a14c68f0df51d862ac87610e7a4fb274cc4871d31509e18c838ca84b011404f542380e20612404c361101150861ee829ea83f011405053c38bf24f0aa0ec33f07c520262088369056a2022a0dc3190ed20e3aa0cc0710315505e039889aa82b0bf488e541389061a6a91cc25904a201cc91c5411808e0d620b2c42702c94f5e2fc93d6a7c70c64a03815d0f5e4f8aa07cb3d073e2fd2489c9130e710c6e18d814f06a550363ba87e2a7c70c640ae84230f62086237bc6f72389059637b86f527c505863a381ed06b1000e0b2800302c1502e0eb93e6a39717248e554098f6209a41f1540787f607cc3a38354a80b1b1412e8282a7c303a49f053cf8636204a2c6d2db0b1a4f3aa01c25100e60962a00c31103b20d4a9ffc07902054ff603e8220a7f7059c0b5802ca79f17ac36493cea7f3009c08053f78d5e0a829fac3fb07ba0cfc14f52ff8c4e4bfa9f9c3dd07a63bfa9f8c17d175d4fbe1ee83d306a9332e5c0817719954fb618e8730900f201c26353eb86aa0d5c02981f893df27ac4f78642a7d31b1462d51c9863a1cf48e4461b8ece186a9f3c31b00594f963a3879ea7c70fec4099147063a190a9f0c5fd035d3bfe8a38eff07c54f7e0279286a7bb487432180270205058e18e83e2801b00340b153db80a211a219ec33d07c54f662f486c50f754f5e0b781aea7ab0d1c15153d387d62c329e8c6f70c854f3e06085298a524b12963c6c9258d1ae613486b89fdb013c7f64e3187fa38c29e1c3fb02de03a40d74b0d8d862c3210cc643275e08641c753af8ec61dac32152c781820a1a93ac3fd03552c2620c8b08a3b712f48ed4f018cae3c022c1c48b0b05484602f9210960f199c583510d8c9249d287dc655275d22d61f788b4990303f4640474b8a4a1d2a855c03321551ea6201910c8f4f0fec87d406580ca4b1a392c7a70e491ab63d486aca573065495c4865882a21929bbc3ff27854b961199376801f01b4007516185f245822cfc5e90b3d406e1fc901a898f0104263527787e24b922b5c4010ad538c62fc8e30a3d3015493b48a388a2228a470c06b11c11cae8a191e886870d0c3954ef58cce3bd2808c05720212c3e1fc8b0ea43f17fc90f4225848a0892935c4b724d524e604089389233015c48c51b18a6246c2928c20b24a14f3630184250fbd2c1e23085fd160d4f2e3b48390a7930f641e782ff0541127e211849ea78f) (q (ReplayFast.packedGroup 6 0x46a46c2843b085a067c5c3555b8f621eb42c884752ab555563d787ad1be21a2c3bb85910b5211d46f4414b86be22948f7824107aa173c0a5875b1bd2485c2c893b50355052e45286ff23de488c6b6875b1c26052c90b4b87a3de485c2c8817b013a2e1a65dc067045608f412088a52a9647bc1ed83df0eb6370c23a85912aaa32ecaacc38f031132ee3d887ad22a90de62d2837891f30f7c1ed822b04820e541c784510f621ebc0e894a10c8637043348dcd098e35d42d293b480cf23e48e388f9045608f412088a52a961bfc3d887ad00ce01b465d95590562556ea9c8e0eaab301b4aac83d507b6080c1af843b085a2d740cf8d7d0b4e4ed265dc3e10f5e0f6c3d682ab05aa080c345835f0b4e1dda033c22b11f208f43d883e107b61eb4033915505a9019e6e1828500ce356c04e810491f308ac11e8241114a552c97688f9235a1d6caac83df07b60e3c1ea87ad087610b4aae8dcf1976556c1428b930eae16d45c6555b80e2067c8c28d74997732ec1d4819f2ab635d2aaec06d1c260da465d83a9033e35f4aadc5b5276955666f4806d1b7d555e6e2806d1c1155563868dcaaaa7129c14255518d1a1c0aaa5c6ff1b7a374c22e8d912a96378c1b48b2f1bae1d6e255875aaa971bfc6e9845d1b221bfc3d683950b4e375c0078b2f05560d7c9518ddf0a2e14346ae8dd9026605ea452c23d0456091447a88a51bb6552c6de554f8e163762aa5c67722f6378434d864b252a375259cc70b1bae1a346ef48a591ea090411e822b048a0f6c1ef92ed1bda371c59c8e0b00da552c3a788e906d2488c1c78d9b10a2229490b8591276a36046f683d507b610ecaa6c42d033e2deaaa5c245045623d497695499c52550e3c18e2aaa731a2c38154a18f621ebc0e8844f0cd6190a59cc24516720e547144b39848a08ac11e82412a7237f422384511b8e37b43d887af07b61eb41ef81d10e9e19fc1b4838f2a86190c32286650cd2388c71387212942389459c954785561c0a59ccdc706d219fc03a8203109e236c59c875ca9430ac435594a0aa87371c1b483e107b61a3416a8e25056212ac63b553988a2371c6f687b107c2176c3d785d507b6173c1ef81d10cd612848fd86431c520e3c346836905aa38941588c76a5db01243d887af03a254e422895430cd6190c34687130e1a1c5c71692ed1c35550e22887b10f5e0744aa186430cde1a343df95458e1a3802aa1c6650cd254fc33b95418e263722a9fc71322f638baa9cd5392a7645eca9f8e110f1e3852a9fd17b2a56380ca9ec78f1c0d54ee33a86771b8554e602487b10f5e0744227866b0c8619bc389917b096a4a542328e2f09ea1c5c70e55378e1a383aa9ac7171c3554ce6f784b11bd554c637f919d1b96145c6e1552f9c1637f42448d2caa5b192c3248e02a74b1a0403287012749543e1fc950e96271b1c3628b12aa57192c243925c867f0cfc13e5529866a201a9cac047272905963d68164a54f0ffc2f892a6aa4f01c49924c9f8ada327a7b4c33106663da2a92c0e10a05548e0998104aa4301bc050551f80624d62a8ec0350115546e1499010811300c408d8088a7bf0a4c9ef52178d02485aa8cc2ab001d1f3629087ccaa2f0fdca555515826e140aa89c3f329da10fa5e4c6c717911f0e1fc87c28e570f9c17486c50e5554463f8921eaa1f1fd43e25475862651d2a86c7f3263d418e3a29062aa170ba42175509873610baa52c7f32949541e21387dcaa0b1a1c93952338f4a0974919926ca627167c39b9312aa07106c0d954f3a9e612542479048a8370ec4a0d490588062412a5ec4132979515609b9454a1f700fc87d544d806a0012145c06d051505ee03b817aa133513484c489387d6224a438c3ed10e13f760b98fdca2971a7c8a555018b4a53e2a7fc355256a0d4aa60c1bf298153f61e78390a9f716141ab54f980fe11faa7bc6950c854f6e27e93daa9eb493c1c854f3a09a122482b54f18f76449c20794ef911e10ba832ce7b1cea121c73b506387fe1f22811d0411cf2408c83288f120c553b61eb83cf06a953ae011801501d553960e894e4a9d317fc3e454e78bca178c60c522187e648829ebc3fd27ad53960ea82a0a9c7199436f54e184f209dc76a54df8cb6197c1aa54d9a9b2118a8c4c65d26090dce20a918906e553760dc8ab4a9b706f40dc8a9ca9b30ff40b58051034d502e1fe940b06ae0d540e893faa9af17f427f54d583a2074c12a54cd83a25332a69c0dd00595346317863d0dbd088e3328222a99f02740a254cd83a6093aa65c66308c14f6e33193da8edf10943b7947e868b138462a433d868a0cf2760c7ad06323b02a64c6330abd531e1f483eb13e153162f285e319c5530e1fe93e7a28e4f9c1f153c181c24f02a60c1b9130d1826304922d037206fc5535133803644caa5fc5f90ad552f60be81b290af4b9c42b926ca513487c94492e0a977198436d54b9860245e2896c2a500a644b2a5bd26d229a2c32a5ad14d0f7552a618994968247048ca5454b38dc207d40d353f18d8a22d2665d3f1199552c632c915aa95717e40d653dd81fe4f7224fc3b7041602f424f548b88da3c5a091d22d02460fdc210948aa7e305d49f8545997ea2fa41cd8c0282c30ef40b0544f8e22419a91fc013002204028c1c32507c5241636987410f85048e09181b5176d048e9168123120a) (ReplayFast.packedGroup 6 0x168c3bb4375829608fc1ef83db071a01943d787ad074e52841ba8a6911b654bc3bb953b0b2236847b9c48f092a37e26d0c065124a34a21bac375242236846968d211ee6349a6d0d21123be3682908c7af0f5a366c6d18d971b2a54ec3bb859108ea4a84a9551df86ce066c8ef88df08ba382a8efc7af0f5a213c428926f250a4a4c0468591006e1ddc7024da19b8e36346e18dc10336142e325850a874f01941ba814b047e19bc1d38dc71a4236346e18dcf091e1a2c6e58da1250a23ec8bd877d1b9936860cd848f079a023469f80371b82143495f8dc4874f19bc0328375029608fc1d3868b1c5234d46d18e13091e11740cd88510dfe4a1447a8cc5879a02348bd8d51006638fc1498b9b1b110e9e337806506ea052c11f83df07b60e3434b83a706ce365c6cf8cc511ea1bfc376800e98ef210c2c38d80924b120c0328d2d1a3a121c9388d271a36161c42143a78cde4a7437f88f5109e46b4313823f00ca1ec43d59211198a31dc15582f10db20e9c8ef8d2d1a621c1469743a78cde01941d38d2d254a34ba1d3c6270cde066c4928da1074d484633780651c16383c908917b1c2a1de470852119a52481424a8e091bf2015c8ff87051c1931de337929d0dfe23d442791ad047e019463b8cc4a3bf01940cd848f074e54bc19389189b430c9c01781fc998b34746cd848f22f636943bc8da098ef1eb463b8cc518fe1ba43c18e3c998b120c3d68cc50dda34c40cd8b84998b1bcc6988e250336484495283a90a6a4f1a63bcc77198a34c47128d71891e0a12662c7ad0dd635c46624c7798ee35c63c18e2b091e34da0a5c06504ae1a7c0a54cbb86da164c8ef4a299c0e122469b414b83a20f7c1ed838d00ca095c32f87870f621ebc2ea85d92942190c22885ab0f261e5c352814b11b629a470a8a29091236546f38e030b2623c2514cd251a3a0da42c98a2894d334d470984891c0929861b4836d1b25236e6908dc309123702120cdbf1b2637a44748df4829717542ec84510b560f7c1ed838d0f5a288c5308a690eae37d46e7806786ce368a032c14b00ce01942418241047a08ac1ea83db0f561eb465d88db114a35c470a861508761fe26b8c4872769333670984871c09236e02483d507be19ac4218465252a161c1ab93e103f91d766c492b91c7d1cd6a9d87351b1a370c6ba8dcd06d6164c19a8ca08e6b0da439a8da11ae2365c32483350e424c8c597473588ba213c46d87350b26384495c8d7c8e6b0da43d59271199a32843ae87351b0d477e1588c7a9977052c0338065048208f411583d50b9e32ec8ef8491276a4bb40d551df9b3237646e291df1bd54ed66ca8dc11bce37548efc45d06ce066421691dea5db19ac8f44cbb80ca32ec03a83d50b9e120c89cd311035532ee1ea85cf18eb04e40d64b878ff21e7a0a5c06509060de40a5476b8e1a386a0a5c23d045609040328067090601240a58b87108640242d385870ed52e1e03883d507b60f7c2d3838f0876461463a84871bd2375c6e18e13170e35f263ac3d507b610ec1ef838f1c0a37046f38dd51af62e1e1b4954c82970f6c1ef814b2ab12296452848b092237e2452ce09090e37ea3b5d53b090601241f083d507be19ac4218465252a15841ab81fd01c60a9435d84b10ed6122c70f88a52a66555c6e28d7f1c3a0da4390929d066a4c8a3b5cdd70e2e38220a5c14b0f0638520a5c483090e122c0a594a10f06381a0a5c76b0d16189c02483e107aa0f7c9da87830efa0d5c0fe814b1baa376425881210549229632386492a5a38742588e2e82971c3471e406780ca090411e822b048a37b46e38067029622941b49548914b371c7058b2f109601c40368449039637b4241804907b60f7c452838f0ed61db4a508dfd090a385c80481330272359c6a58187015a00f489c48a59b8e382c597884f235a376c21683a9074a067c1938d81276a08060a785af02e1052e122822b1b8e019c705823d048237b46cd88df06ce213c8d68ddb1bda10b40cc83a880cf08f41228ddb0456371c032848304821d6c03382b1055e38942b38d6680cf371c6f68d9b06ce0f7c1ed838d09060f840a5856705aa019a0a5cdc71bda366c1b383df07b60e341f082d300cf376c6f683d507b610ec2168c7480cb09140338065170e382a032c067048a229437f82411bda08ac6e3823d1bb608046cd91ef0f5a01b4340800f165e485c33d806505560d7c0a58591254638925c3c245045608f412080671bb6229437f8ded1b8e08043ad8d9a84071c2471142018f621eb403487d706ce19ec33782012a8e3892033c8a523de1bfc120823d04560f6c1ef954b00ce0e345c3919d0cee32ec6c98d5725da368c1b48b2f0406365c15884ab0ace367a976c7ad072a365c036800f242e19ec15585912546367a65dc6770f621eb403487d72522081433d8df11bea0aaca9c4b8784560f7c1ed824100ce0e3411e88a52a9647bc1f087af0f5a363447c953b1b8601ac47084751b9e16443bb868b05aa54c46e58d5b0a1a548c6e248f989560a12033c22b047a0904452954b25da23dc8b680670cde19dc47c953a80cf08ac11e8241114a552c37f87af0f5a019c65d919d040a4a74155835f02962e1caaac6910b521dda5c3d1ef0dfe19ec94e835f2aaa0814155919d0bb61ebc1ea85d507b6173c3d685d92ab64ed43bb868b1c1e)))) (q (q (ReplayFast.packedGroup 6 0x1d3c339838f0d3623dc47a916d0dfe4b746e18dcd00fe131c6ba85a5235d016e24a864b006e1ec43d787ab0cd21a84339869b11ee23d447d916d0dfe4a1496c91f125ba158426a874d03d607941a886df1aea37240d08375011a023c69f805b0216490c6ad46a18cd2125432587b10bb61ebc2ea85cf0f56074435084510c8647ec337869b11ee23ec8b6928525b20f342b083510e991a863be8e12879b373c6c4805f07570684534435b8f62176c2ea85cf1c0a37e422891fa859b1a843ae848f00ca1a6412b814b06b60eac1668dcd0f1e3742166d4a10d16373c33787ad0c9245ec39088f724520f3442184af1b8a143c6ad82cd020d0f362b085870e720cd46ba43ab88d6528434c86971b961df46e686490a1a371425792bf108634fc2c38031221235d21adc75d0d425284032869904ae052c08683ab0d16169c3be94a10cde0f541ef88f106b6246414a829305fe0f345cd4c8f806200cc69d4b9b9c7249246c243cd891e145c5cd917b11ea23ec0bd92851aaa34e40d083cc97371c1471748f1891e5284337814f0b0e210c25788f11c36387428b86491aca01dc14548f1891e23c447a917b0a1a38e2478c6ff165e143c1af850d031601dc6b543ab8d421d74247806108d6528433780650d32095c0a587ad0d2e23c45cd8e3f075645ea5cdc78f1c8523c624780610f5a0d943238649198a041c71782f112322e6c1938d83034224223aec6a100ca1a6412b814b1a421d743c78d368ebb01b4a5080651a66192447888430ac2161c68d83350eba34d49118721264523c60368483095e0d946958d350a1a1a2c698475d8d161d72350d4a100ca1a6412b86a11a521efe346875d9b4234c2350c14b00ca1a6412b8687a942331424d8dc31c1a017c32387051c1e1a2c70983650906210c2c385851afa23ac708449ba94219ac22787b10bb617542e781d123f61a3424d8e3b0e0a002224dd4a10d1a126c7168dcb0c8e017c1b2848310864bb42c28d8511d638e224dc4570e0a1c2c9088e190936210c97685851b0623ac717414b80ca052c6f394a10d4237a4343868d04ae1d746f646a18296379ca5086a10d3e37b2350c14b1bce52840328d251b7e017c34c848f04ae19bc3d68cc51bde1c146f892a5075723d437f83aa829701940a582571bda1d743d587ad198a37bc3888df71bd618543fc82f7020d052e0328d25029637a42448dbf07c20f6c3d681d1047e197c6e987bf0d421a0c16a8df105621ba464747bf9ba636fc3d883e10f5e0f6c3d6864304820b546f882b10dd22822120c7ad2855052e3d887af03a211440a58ded0cbe51c20a5cdbf03a204340328d2500be052c6fa84510d32095c120868d0ebb37c43828cc51bdd0906325867f00ca3494223805f03961ec43d787ad03a2190c33286691bde37cc94b872111ee23d497186ff0d560814aa38df0829711443d885db0f5e17542e787ad10a616a434891fb09061ddc32286a306be081c6f6410d80ca1ebc1ed87ad07be0e340a5823f021a34946df8ded1b2619dc1208df50eba23c46f387bf1efe0e9c6f44f7f8cee017c47a88fb0dfe47bc9428b2f08ea05e453448f1a9421a2c6f885d503a2113c2e787b10bb619ac8fd8de900ae08fc6f6850d1bd61c148ff8dee8ebb12542478de71bd21a44a50424180ca04346928dbf00be364c0a5823f1bda0f541ef929110a21bfc94288f504821d742418495091e379c6f492ed12322336a7d88428ebb44346f98b9b1af200cc7fb4735892a1a6a120c14b047e04346f680651a4a0a546f78241091e1cd46f442418e9e090439ad1a50e0a37c21bac0310c8e3dfa1a7c4e123e104360a5823f00ca0dd43ae87351b8e366c02f867f25ba066c4289285252637f401b808d090654bc4848327119a04349b481fd1c4e189c1a788f0919b00440298d81119a49c2949c23f1b8e4b7442892850336043448c83271211043611f8dc700be0a4c17882ff1a9600c4043810d020a359a39ac14b06ea1cd466292930e0a3722949ccc50eba017c96e8851250a1c146ce819b12120c9c9498a691bfd4a4e662891905263534018811b010d48466e28dc11b864e7c6e4473586ea052c3ae83df07b60e3439a51df80be0d9239ac673198a1cd46e48d8d1b96191c908869b11ea47bc47091dea423123c8efd1a51b851cd6662867300be488c37f88f50e6a367c6ce92a5091e46946cb4cc58f621eac662473580be488c37f88f510a24a14339819b12120c9c39a8365011a0f349528645005e07f414a82931a991cd60cd8909064e017c9118851250a29a4241848f0e6a4694700884325da16146c292b91c7146963d889258f5a4ec239ac74f0baa17642d58df9108615842c385850e691d7611f80651a5a348468e86770eba3684698868d1a5223a42c989249b431ec43d587051a5e331614a94488ebb4a4437f88f500ca1ec43d787ad03a25284693952b1a52114432186651a5e1c1437c8d3086eb052c11f83df07b60e3403287af0f5a0dd43ae83a71a691d763d787ad0eba373c1d3c691074d1d7602f88db0cde1a447148da308ba066c42886ff250a23d45348e05198a120c42185870b0a1d72534c4952349236e02f84510f621ebc3d681d12942190c32288db14d20e9c9d58da294d31ebc3d68a6891b71ebc3d688db14d30e9c71448db8f5e1eb424a8e05074f) (q (ReplayFast.packedGroup 6 0x89c01b935711f64a14534808b034604946e9405b80ca016c11d814b040636f469083751b8210e46e1861f0f16373a30fc7951b9a125488688f711ea45b48f78475098e23842b08d751b1a014c90c4439892a00dc3ca8dcd0f16373c88688f711f645b49428475098e15846ba828500a60d1c25181711b8a053c09490cb1b190dd6101805b029608ec6de87171b8a12bc9ce95408407080c032805b0f3634da103c7b10f561c5c3898d2b275234ba101c14b00b6081c425916d06ea187c0a583752a5a052c10386ff11ea10e410143758296080c24782070dfe23d402d823b0f2a0dd49ab8de086eb016c0a5820710a24a1437f88f50406123c3ca805f2a3e1c4c0a5805b04764974324871706ea144c70e461f8f5e1eac1a486690e9a15843c88e0708eb192c24a92d88407052c02d823b0406528423a83bd0a2511d623a8717167111d66ec8e090d1a1daa101c05b040e2144942884b22da052c11d820308ea125c2d4c4951bf511d623a8dd50e2e37ea23ac05f0f5a00dc9d0808b0a763764704870d0e26386c9d98e188407016c3ca82070dfe23d44289285109645b402f814b0cee08ec3d887ab0406120c2518dd71bf2547c38980372742351c70684d50cca0a7436f4203aa5a1cd46ea8df904065512103c05f0296016c11d82070906125c24a848f077a11d46ea85131bb111d68ce867b08ea144c6fc82031c01144e0f4891888eb386c70485671ac907a602b83e107aa07a2178c6470c9238bc70e939f1c21081e0a5805b040e11d43c88e07006e0bc223ac14b040e144c2d4805f00b608ec0a5820708ea23ec942951f11ea47bc33d919d0cee4a741af9197055638046b08d45015e187c9488d9500ee1a846fc92171dee164408591af011600cc6bd46a18f621eb4aa8461f9c021ec43d695391c0916a602d823b0296081c23a851311f64a148cb803705ce4e12289d52d01e911d633b805f1baa00dc32582f11bc21a6c32588f711f645b494292d9098e29a42b08d7700a60d1c0b8814f032e3642178c64b0f5e1eac1a486690e9a15848be82cda2be03d2103c14b00b6090c11d87b10bb617542e781d1089e19ac16682f1040e47ec6f1910d1bc21e446f2420785e252848cb82ab1bae4d5c6f0877f040d0bc6a50867700be4a741af88f511f64a1423a8ddf0d1a1a2c6eb8de3252236442898d5d0a1e46fc1788dd88a2747bc90b859100ee05ec8d7810b274635da23ad54f11f64a1402f8475257e046c6a04475811600c4178d2bf1a810b3602f814b0cf60b34178953486eb19ac3d887ab069207947178d4f09fa1b7a178c14b232e0aac91d42cd80be19eca5080570296016c1218713059a1a2c8ff8e2c859b1c4c02f867b29420bc434682cc85e3528434b939f1c590b36a5091970556081e3d6949084071ec41f083db0f5a1a342b382d30e0507a695f91ff0549052e02d82430f3638aa086d4a11bb61a34712810d1a960a74101410da9421a347128ddb07c20f5405d82a5273e1c3c70b405b80ca0f6c1ef810d0296016c10382cd04ae371caa1838f1c520dd470581e900ae0bc428984751b010bc63d587ad05fa127442185850b6e2e1a0f4c4512a8638a41b487b10bb61ebc2e787ad03a237f42d481e9052a0a4c17886431c46141c6a5868d09c231e471286eb199116a603f8e290f5e1eac2898d8111d611d4713801503d607bc3a685af0315144e0a785a5286911d60d088eb1212389c193936886eb052c02d82cd1b8e081c03295431c524b74428928500be11ac23a8dfd2a5e00dc1ba4475859a016c103814b00ca095c6e3954308d61eb4a50869708ea0bc408344759c52246419381a312110f362868e1686eb068c046436180ca022c04384832a5e068463b42cd8d3e074432f80ab047e081c0a587b10f5e528432182cd06b71e5c70a42cd87b60f7c16684890f0e0e3c1ad86a514460da43cb8dd086b7373c6f183e107b61a9412082d51c760ac44ff42cd8f2e381a103c05b00ca34b43cb8d3681571ec43d7845128e1016e0a5810d00ca1a6412b82cd00b6348469380ab1a52169403f80650f7e46020a6c04f052604b492140ab80ca54ac325848700da0d9469a84470cee072c0b987a10f5a23dc47a88fb22da1bfc8f78205253a11d4155835f06c216449518d310a2e144c28686f11a3234ac971807725be04d477b85551a2e02ac01e880522fa47c42f393c511ae0534263872480b70b34032869904ae052c086805b040e00dc32583518346248a103c48f0cea37041038e0506a2123c03086750f5a23d447d86ff23de4a14102929d08ea0aac1af85912546380428b8d6100ee4b7c3ec8d44840f4b74903835a80b70b34032869904ae052c08681d100b637046fc805f040e4b7437f88f506b6125c44b8dfa86b719dc1a8d2a5198a37fa103cdf90f5e1eb4702835b0b521a4442986450eee120c88f405b82960434325849500b60d44103916d11ee1a6c07a953b238e373a103c10d0296016c1a884950c964b642b08207250a23ec34d80f50c3e37341ba95291ae9081e086814b00b60d4424a86a1079a081c6e684c71ae9081e24a864b0f5e1eb402f820714d20d7c0d095551af91a86325849525b21584086814b00b60d441ba805f034629a21bac14f00a61ec42ed85d50b9e07446e18dcf08a247ec0f6817086a3125432583db07be) (ReplayFast.packedGroup 6 0x37f433584830242352c01894a10d1a38949cf8e230d56016c80881d10c3e371c0e585d508a2173c3d885db23f638a4421856108de13543379017064e09c497685851b02389c3908739121a245c00588ed058a0214006400b921a2444476882300160322178c08f0906125c178845108d6016c3d885db0baa173c0e884390cd6405ca5088430c3e47ec193868d0ac211d423b8e1b1c76161471c87210e72243437f9291112e367a23bc1d10cd6187c235805b0e0a1c34285939b0d0e38dc3cd8dee88eb48443828dca8873469470087050e1a37fc6628dd485e3023c235848305e254f4a9642f180b6405c421874905e108260478d2729421a346988483024a34b43858d2b29421a34698805b202219ac0928d2d07c20f549cf81211b420a92047c4510f620f842ed87af0baa0f6c2e787ad07be0744223808f0c96125421c861f23f6190c337868d08ea016403f807b00ea11dc68e839705ba34646908d351a620db415d81cb18f631fc10486ef0ea24cf223ac08f092a074421c861f090612442638d210f5e1ec422886430d1a34c42ea85cf0bb647ec69a8d2b00b60f6c1ef88971a3a0e5c1b68da11a6234841f083db05aa11d469144c780b6200221cc08f092a120c33486650c4e192c22383db07be24ac945805900fe020403a8d1d1a4234bc6998d190cee469469886ab057610e469a878b071a022221cc1cb0e420db4312887b0411023e02d8125011e34b424183a780ea2002092c1d10cbe02aa047c493088e120c02d83e107b6385c04787950f16389c71486530e42225c6cd805d024a4c3c6e3836d0cfe469471283a700f6464c21c8ddb05aa11d61588bca887304d42d9854c874f359c6e381cb07c20f6c3d68e2505ba0aec1048c7f10961bbc97141258f160f6c1ef929b072d023e24188971bda016c1ed83df1b36066c0328dc7071a0d9c02d8b3081131ebc3d683a680cb4c3c669893880b7016c04784832536023c044805b045a01946948e0b092e125470481251bf1023e02d822d0112023c70582271bae052ca9b43cd80ba066c534408f83a2016c30f86650d2a089c116808f1bb637743d887ad0e0a1be46ef408f80b608b404781d10c3e19949ad8e1706c31c4c70c41efa2be131a047c08900b6089c11681d1011e19a430f86791c15023e1b0805b044e08b40e8808f03de1a5430f94a10c8a15fc3888ddb1bfa366c094803709b2017466e42299c4e37f47148d810e4254a20f7c08f0d760f341b0808900b608a4113822d1bd2382c6eb84392a7d023e1e683610112016c114822703a2144c0f7866b0c3e37a46eb8e11025245ec47d9285011d07be28983cd06c2016c11482270d4219940f781ed1bde37fc6ee8e2f2a7e04a447b88fb22da4a1423a84c7271215846c192471b391a86289808900b6089c0e8861f0cf31c5c6eb461f8f621ebc22894f68a27022402d822d0f621ebc0e88e0b1c46114434a86650c850f3602d822d044e0f34044805b044e1ec42ed85d50b9e074428987170ce6375c6f18ddd08a219948fd45138112016c113822d0f5e376c7058e230e1e1144332933b1c490f3638a87111bb50d86044805b044e08b403287b10f5e07446968d231a52114434a83610c850ea63d686f881130194044805b045a34b41138d230f621eb43868db11a610dd62d3837486c319943898d2e824b016c114822707aa0f7c2578124822b04544214125824a210a08ac58729f50226235805b0452089c116806507aa0f7c044811509061234a9788431c2e04962c2858706ae144a08ac05b045a0224030846b0f621ebc1b0844f0cd6484c7128115114e207c09280311a964afc1e641158112016c116836129421a4c3d887af089e19ac9098e25042a084c107866f044e376c1148ded26a2164428681151c2e068c40d8513235a0c9c8c7436180b6089c1168089045201842358dfd006e049440a881b23de46b40a58e250a2e359c1b08d9b11c255221b0cddb1bda0f541ed87ad034610ec21683a906be0a64712867926a216441ba8e290eae2e4a092c05b044e08b46ed82291bda04941b0414b8f621eb46d8408980b6089c3d887af0cea123c0a5844f0cd6484c04487b10f564a941c5850b0e1a386c9d48e2c8a171ec43d58ddd275237621c5c7170e16377a044c38b00b6052ca508693042a084c10787b10f5e19ac2279213091e018411388fb250a142c6ef850d1bb24afc6a081a30111142e247867511ea47bc9a8859111f64a1408a848f087323ec9428129011f068c047411580c2045401880330a1605cc0c58439029e4afc6bf450b8a1635444708d3c8a17187c47092bf1c3d0456046808b0342066c085811d022a10e4285861fa57e3662285d1330316040c0a78d54887334ec8d78d3c8717016c0a587b10f5e19ac22792130452089c6e9870d1be1052e247806100b608a4113814b0716374c6f38df3087207ac0f2952b006e23dc47d916d250a4e8404584d50216047408a8d432486357a1c5c14b091e19d43d0838b006e142c0d0952b11ee23d48b691ef08ea4e849a885e7246910e633487af0f561d342b0952b22be11d21c5c14b1c0619a402d82271baa1ebc3d687131bfe1c34700942b26750dd63d787ad0d260e2c3bb42038efa38120a5c48f0cea016c1148227029637548bd88fb250a4c740d18de68297016c114848f00c2))) (q (ReplayFast.packedGroup 6 0x305c4e2861d0a662af230ec3d50b9e0254a0580cd035915fe101805b00f2131c3d591ab0f6215fc7138711290a38ba2bfcdf300b627143d887af07b60f7c0e8865f0c861a24342838f1b9a38fc1b48bee8757197c08642038756080c3cd8d8a875701e46bf84c70b9e17642c786690f2636043d887ab0e221b5c6c1420380f2131c6bf820307561e3c6c543ab80f235fc235800b00b61ec43d783d50f560f7c0e88d8706ae0d440fd80190092190c260850d0d063612101c05b07aa173c3d583df0bb2199433494371b06361c2c784d91826306439b8be280f315fc34382030756192403c86930c3a37da349c2b30afe12ec69b461d8cea002c34d88f523de23dc8b688fb1c0e4a143d0861c8aff0acc25d820307561924343807900161e843c18e051bea34d4a9588f711ea23ec8b691ef250a18721d5c0790afe5522101c0790afe080c713877d1c51080e03c83ab0c96080ca9643ab8d0e01e400587a10d2e23dc47a88fb22da47bc94283ab1be6380c30e924b1a65187633a803725b20f349a891f10aa613142f3861c87571a1c03c800b00b6074433491ab075638146f38d7b0d2612ec69380610066068404646938dfe1ec43d787ad1382304432186930d16370470086f3001d0eae02d91ab00161df46fa8d890756492c69a46978cea1a5a1d5c06107551a86005924a8d2f002c34d468780f21e2c3cd8e428cff06f45594351981e302439b8be0845301241a3945f02e101e603c82b282970e3c8f64079845201e43a7857f00b60f6c3d587ad07be18543c784bb0ff21e6c2dc842906a238947138d2d1bda052c6e3838f25ba0da44278bf717e246b439b83a486a308a43cd87ad09761e3c03c87b12a5a19fc1a88db11c010d463d887ad1b6234c41a88df08cff08a43c7952d0f3612ec03c800b0d0e19fc91d8df10cfa372a343cdc10cfa379a33fc2ab0cfe34841a88dbe8cff19f469291970dfe23d4a95467d80da0d92327c7b10f5a0b24a14422980f215fc7158e3d1c0e08a471b864f0e263792327c2291c6e1eb48a7864b0016016c3278fed1aa613849a393a08c9f016c017803d03f20a4c6a942298c96002c02d87b10f561eb49cb8665198a1b5ca248d531bca1354138803d23e2225444c86ff104604446b781df020e54646e8407980f208a438687051bca331471b443980a64aa2114c0790f561eb430a878f0ff21e6c21c82288b0b0f541ed843a845354b4382867e80f31d3c371857f08d6161434b86270016016c3d887ab1bfa38ac3c7879b1c4e37b4329822900a607e43279397198a1b5c6a58ddb09aa00f428b91f11ace227403c881f26fe34b403093588c9f1e6c3d687ab0c2a1fe41ea83db0876388c3cd8ded0f5a1eac30a87f91bfa016c2ed85cf0602193c1498d2d1a96141c0d1811b09c22aaa21cc3d507b610e22c2c58500b607443d787b10c861eb437489d68b0b19f43a7857f0892002c02d87ab0c8a1994334867f0e0a1aac3848dfd1c4e38ac6ed87210f3637b4114864f1a5a00dc0d185850d0e22822c2c67d26e21612343d16d25c647c436189a48cff15fc02d8e231bfe1c346ee8e370f3637bc1a88da10c9f12ec312c13d014d0d4601b83508b0b238428b8d9b1ace01dc927457f89720aca289c60b098a3daa288cc110dd62f3a159c00b0509043634e864281971ec43d586d68017032c005805b202e120c42192c90565002e065800b06b6032c08687971451142e02d85db0b9e33149ef8506898f016c2ed85cf0a024e5c27f42b387aa0f7c3a4939081970acc086800b0906016ca978d2d1c16404480b846f10861234138832709aa158470b92bf0b0e352c6c08c8f0007046c0ce80cb000620ac41244779ee634a42438d268873331421d43a78c1248b455881b716050b169028d2b091e3822159c10d0906016c162848f090e0acc69342c580160434241805b1a5212546fc82b3a022405c23793c310850436162806f0016120c15983a7087211d4086865f11e611dc2428d650a2e386a23bcd610a2e380223ac00d08dd0436452810c88730acc00584390cbe19ac4528e0a8873002c1d393bd1c1a0acc70480490906016c2ed85cf03f20a4c282846f114a382c47987071c1d0e9e00582c505660f6c1f0806f00e60b4c3d68107074e38246b185111c1d0e9e1ed83e105a61eb408383a71aca14346b543a78f5a041c28b850f1c350ace162806f00e2002c241805b07c20f540538139027a0e9c1598487087211d480884b1054911d60d88d608873016c6ca81e920210ace00582c500de01cc038805b0906029c09e83a707b60f8416980210f621ebc2ea85d903a210e46cd8d910cbe190c34286830b561e741594439874e1ec43d781d10872371c6ad865f0c861a0c28b8dca88730e9c1ed83e105a61ec43d785d507be17640e881b11ace357432f86430d0a1a0c1cb85ab1ada32ec6b543a79ac606c46cb42b387b60f7c1cb82b31b3e145c6ab42b38566356c6af83a71ad90ace21c8dbf1b9e372c2c9836b056631ea21cc5171be238ec1d3c5931fb90bc60d88d9a858b0124241805b01490826705810d9bfa121470b408f8396473a005c4830016082402d83a68017023c092848300b60bc46fe846f108603249cd800d1c46002c32785851c4d0326092805b021a4042006c05b0bb6173c9cd951b0a09002e1788125011e) (q (ReplayFast.packedGroup 6 0x7bc6f740838452388a020c1110106032c29084c70082002c02d8df903be13041498e0d272e40146a34293808237e40ef80cb0a42044404184c1098e002c02d84d9180d077e020835a82230104088812503be375c0658521098e1c541148e0c83bf044402081250196148426387b10f5a01e470687070525044606580410222382c14a87111c19044608881df03ea0a543d889251c590a560658521098e08a2111c4510f621ebc0e88dff1c021994346864283eb1c2c06541df822211440658521098e002c02d87b107c21ebc1ed81d11c4637f469693970cca01e46a5861f0c86376c26d8dc70d1a389416a82b10956322a088c00b11f204420e5c7110195044606587111a59032e08881cb0082077c70580cb0f323852065c04103ea1a74020865f01961ec43d787ad03a2190c1118dd70e121be470742238cbe01046fc805b0a163fb44e284e11a8d07d632f800b00b61ec43d781d103ea270432141f59bd20f6c1ef86850d12384c0a58dc283bf07d40e5411d8e12376a088c11d0396077c08880410d4234a2088c111234a34c20efc11d039601040ef8e0f0196191c020800b0e2638546eb864f1b86017c3cd8de906ca1e0c70941df823a077c8d2879b1c79077e08e81cb0196191c8d284a30d32002c02d83db07be37c40ef884700ca0e346cf8dcb17da0dac46d41df8d2a1a446e591df1c7504760e587050195044600595528197010402d81f51bf238349cb8cc51a8e375c01e80cb1c1654dc02d811d1a52088c13893971a8e00f40658e0b0c9633146eb800b045213549d0889922da208c47b81111ac6077c07a8dc2823b016c9cb8d47007a032c7058cc51bae002c3d887ad023a1c3470782291b6213546e193a10483246c9c240cb998a375c02d93971a8e199400587b10f5e1eb40e880cb048234a408e82951b861a2443f86430a8250ac4bb86e91c1d0a5608e87b10f5a017c9c288150dfe19ec149d36b1c1d0906005805b07c20f6c3d684bd23b64ccc70782d50a21080e08e805f1ffd07d6005935a83df0f346ce41cb8f621eac26381ef008238240928e170396010470481251c2e07d46fd864b00161ec43d6868d0e261bec6ec8293059235246e282cd069d07d66fd84c700b61eac0fa8d49040638642708c190d8a2f02101c7b10f56538a0facdfb0016016c02786e103f20c9c3348e1d03ea0d1c6bf88070e42387c3c28e2083eb010470481251c2e016c02781f90cd238749cb8e191bf6192c22384c700161e843d58deb03ea303c60c84ab0b72135c26f85b51a562cfc60f8c210336158c9aa859683eb38840fa87831c3d07d688687210ce623d40fa8bc113621afc47641f58d821b244e188ec83971c1470d418d8f621a0c1d4409f8e2a376a03cc7b10f56199414a86de808301e402084c70f621eac04f94851bfd027e03c80411bf6027c3888dfc821b47bc37f844903962cbc90b87550eae23b461486bf1835027e32f8079008237ec3d887af03a21c1c70086830482190a020c079098e002c02d87b10f5e07440c680410cbe027c26c810d180d027e02080790c3901060c6809f02b601e4263805b0b9e1eac2ec80410cd2163c0fa87111c3a15b42bf41f59c2e389c26c856d182501060c68651013e010403c84c70892002c02d87b10f5e1eac3d681d103ea385c26c8c19138a270c60d91f10d7a190c44a87070cde1bfc71288ed24261a2c6e38e290ea62cba0fac18d0e22063432880790016016c0fa8fed1a92080c1a741f5831a01e43898dd8831b01e426387b10f5606340f7d4851c31063604f8079098e1a1c0f7869303ea194c2b682291c460d440c6469382b60f542e780bb035d07be04f86870016160ca9581ef03e91a1e3c787931c56160c71b805b272e354a25fc5b90b6e3032101d16d11ee54aa04fc203013d0eae38b8ddc840716e415941f580b638bc9cb8d4e831b197c005805b03ea4e5c7f68d2f1bba018401b92d90252335a04fc05b0406014c03c84c708d6002c04f818d1a56018401b83ab1a92187470b84c1180e1384a958e1911f6311494293591bb104364e2810c8757016c03c93971c320eac6ec84bf0c3b1e5c71044bf8e26385a1d5c079098e11ac005805b0f563fb4149865f0982303c60386c9177d063604f8079098e016c1d58dd9097e35241498137031912fe04f8079098e080c1148e1900b646ac70e8653001613841a78c0722da23dc25f952b1c2d0eae03c84c7075515fe60f86c318250eae114800b06c2385c25f8284869f00f41a742298f621eaca42409f840601e426387b10f560eac26c84db013e197c11486d706a3197c005805b0f621ebc0e883510c861a0c2868e2c86a312fc4e0422980a6016c943865f0f621ebc0e881f5272e3fb46978ddd0252143471686830c86037c4a641f58cbe1ec43d586d71a99027e15984d909b608a403c846b098207d426d84d900b6014c1a8809f00de01c42bf93971ad206c46ce457f8a1e34e21a8c05b2356014c2e7861d0c5a15ac0fc41f580a6016c2e781f502e215aca2f422980b646ac03c846b00161eac21c83470cca07d47178d4d06a2130406f82288757080c03c84c708d6002c02d85cf180e304c1d58ffd068e13040fa856b04510eae1018079098e016c4e287ab1832002c60391ab00a611ac3d887af03a215fc39b8be30d0e0eac26046878b76) (ReplayFast.packedGroup 6 0xeec0e5881d056712cc52883cd0749072e4d183a30966294426f87ed152e135c7188a8107760fdc31d86350c5a00ac0108019089e009c9e08cf928721b5c0e58a030df61bac85f909708b2068c5318eb509760aca26fc4b314a20eec31680190152544c0da896d10920c040fc44d78e8a131e3f9921e897f1b6c83143a9a782438c1d444b3836e268a250c02b0032100406f94bf02e2069a24ed3d51fe5126e29392c488eb1b6ca86445f877e27421e6c30313a10eae2fe80e1035d0ea636d92e0874b268c1d1c1b512d90dd620281ae835317f40d44365863210949e5435b87de450c2cf400da27e113c703800307aa0f7c0158019001a15842b6835b1b1605c41aa80031b76114470a844f06ea381a006c44f1c0e194c0018dbb08a238541b285b907460e940068a1122da0ccc47b8df70f3a497471543a588a238542278e0707aa008400c84851452388463a80a08747000c6dd83d507be0c9c1aa83758f3a3c04715436580060f541ef835b14260d541de89c886b7000c6dd802b00320c9c19b81711b150d4622984551c8217721a7c42528350d2607c8f2c868f1beca1d41fb848a07ea177c1bb131502362f9808c859b445c36c42b38a4e43da14ace231c5a1c346ee42938a2e3caa138c0ef1411090636186c513d108a626286e9083603c472e4223814221240524207848a1a9a0efc27703be0982101c0f112a507d620f920283df28f422c8a4283d34a648da83a483bf21ac17741cf80424fe20e6c7011fd5072e53986c3152105ee2418546825317bc5cc412584ee4e9208fc4951d3104560e681cf0ff5044617f81e50545043645884e281eb184c307913e81930fcc220408d8f5a180c89f408b8ada117a03cc6272575016e02e80350336023202bd4f320c901069ed8ef5035d00ce1f886c50bca1eea006c04322f9002e2f8950e8007016c020901707aa0f7c001800b095e0452005c00d00f2002c70b400d8006016c020901707aa0f7c25992c91199002e03c800d1c3a1924005400d80f21e3c710400b800601e46f580412942016c80b800b07aa0f7c399835725da161c7048803001a37643868e1b0d1e1a2c6e2867d1c3d000e03c804100b619ac22787b10f5e000c909803300ae386c3828e190e1a4e6c6ec40578082000c3d8844f0f5e19ac909879b1c7a010402b91ff0f3600cc01cc7051c6d00ce02094a100061a2403c805b202200e40f48e16800701e4020805b2022000c0f480330f3a385a019c78b00f2016c0209011000607a470f9017069238743908dc50cd610e46bf8dd9294219bc193800b0c9203d447b88f511f648a437f91ef250a1ce48ce92910ac235946cc884323fa12746958e092aae00cc9a8808b0b22042c0bd40038f16016c020901706921e7401c80c9095e1e6c00186251a6d000e02d8041202e0d243c5879d0072032402d80410cd610e4a8d8c8f095e210c2b0846f09aa1e6c80b9011064e09c46c580031aa5032602d8041273601e4a50866f202e0c9c00587ab0f5a38746e28475001a386470f86490e4212744018e090ac21ce4086890c8073016c02090172022546c335843900f20c9c1388e171b02352c25786a1007211bc4218d2d09aa158400140798082016c80880570a4201e425a846f08ea0294053806f01c6050a04fc4a12419020e3ab800880f3027c020866b00b601e404184390252044408f812501924e6c711411f80825284337800b00b638347058d7d272e4e6c34186890066351c6eb8e0f03de370a088c05b008201e404f81111c1a4e6c33c41118a420104088811e8253016c0208079013e52846978d2927360494346838b1a59020e04180790082528409480c91c16375c341870f1c1d04a604180790cf2047e02094a10d1a0e2a041c079013e0104335805b03a24e6c7068d2f1bde049430f849b1c4501e6290804103961ec4020844f0f5e19ac03c921329421a241c5808280f30104a50866b00f2348c103870f1a5a1a0c6984079813e0104005805b00f21c5c387811f1c4a14c425984bf1085047e02094a10cde002c02d87ad0d06388c6e393971a9600c40944079823e018404f80412942016c00587ad1bba36f49cb8d41006201e46ed838b0116205437f9519020d01e63418078825349fc101411f813e016c094811f1bba4e5c6a041cb801a200c2dc84748223127423a409f8a42010415981110e22010415984b3013d044600693868197382c041c50d1c4901e62868dde8083010403c86950ce101e603c8041024a0444065800b01061c446fe8ddb1b8e00dc32884d90252053612091f0810701e402081250222032c00580831bfa371c01b865109b2017c8f8889d103e022c02081250222032c29084c7022e047c6b3814d1a95020e0e5807980820494228811101961484263800b0f621ebc0e88079052a37fc711803709b635340418e2d0d1a190c3348e2f03be372433b805f0e2e37740a68d69022e0e8a0efc2950082020c71681251c46032c02d80811fa60eaa041c295008204940fa8e2280f301040658521098e016c1f083db03a2020c6ff82230cca01e4371861f1baa0b546e082b117a1020e02081250196148426381df010507be158820283bf044401b80cb0a42131c8f3889d22da207c47b82290c96002c0ef80f51b91077e02081110016074430f86691c5e4434004878b06ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362c6d2814f00e2214c1458e1484070e9412582031ba237dc228c14b089f1e1c721414b87b60f7c3a7814a840751549728202874b38846fb85db07b6173c1ef83a50496113c70384851c2a4bac1ca845b1b4a0e447218e3709fe0dac26c8bee889f38841d2824b1bee000c6dd83d507b60f7c96492950faa1e1c1a98f691b4a0e44721836b17b90e96715848b092238547038395252a1e7a1a2c79d1c550bbe710850f1add0ac67038e37000636ec1f085db07aa173c6a982a70a0e09fc1a242039c6e38840018dbb07c2176c1ea85cf0a0a354c15384dd04fe31520f7c3dd07a60d4a068c00d01a2534a0e5c00d01b2402a088cf2f1c9e064472f40f5801a4e5480540e9801a199499d408d802a49e2015d2d51281009e966933480332314457400d80320034013895d036e2522013c00d004e06d44c54027801a0704177402184ca0bd416c4019801a023400680f5131603a42d98a4902ee00ac01081870b6e120c31d862d0032113c2f98cc3226a278c0708a3d03de009c36f8fa90d92295a07ac0e90b6e18ec316802b003217cc661913501c2009c36f84df036e113c4c9899912fa11643648dff01ea430a081c6030fb5009e015856b004e523a074c00d0c8e023630981ca804f18ec31684be801b003401383010c7618b406f92ef0942438c97d86d702223fcc21c82a2804f0ac400681030396023401080270a6204048ec895304061bb478f854b0bfa03a48b242b1820606f40e5429581be0a7a137c7e90f8d03ae3f99376801b18ec31680eb0bfe003423a424385ee4bda075c243001b4bbc0758103001a117c2a681cb04de16d430342438206072c07585210372264c4be9363135507e644480a8839f1064919411d88421f72075c103039615fc977810303960474350811d0c6a18b40fc86a7077e113c0e79379215a114486681f9023a03ac11c8241a71a3a8a075c1cf26f2113c8568241000a195c04690f708a243340fc903100da03ac125905f0cf6212c8d0917f1daa4a0428b8f1c81d7090422781cf26f242b422890cd023a093c7518303091203aa120c08d039e4de487b8451219a113c85681f9023a18b400c823f03fa090c116822520be0fcc8188ea3056212244ff8cf901d507e631d862d0db6073c08e808d08a2113c86690f7215a43b424380eb074a1144866844f215a121c18189c081d729744f28019004e03ac92a8960839f1aec12087f325c1047631d862d08a200642278027023a1b6c0e784c1052a00140fc809d047a03ac22a84530e0a1c2482e4453811a3b5c830827b08a5115604690f721da0e96386905e852b18ec31686db052a0e949704453811a113c8578019004e27a44da84e1013a03ac76b43a58fe60a562278451039e18ec31686db023a090414a90cd215a43b43cd878f211e114c87c42cd84fe09dc82f42958c7618b436d8294839f1e5c31d862d0db604740e78295848243f20e7c63b0c5a1b6c3c987c2823b040c29881ca801b17542e7811d0f2e1e4c006411d8f5618ec31686d9039e0a5404682cd023a3892166c08d0e261c146ef4295811a0a520e7c3a5059a04d40e7445386663c021d2c7ab0c7618b422883a50dbe0904706808d1c5a145c6b443a588a6114416685cf0206113c22a83a50a0e38343378451011a383c2a684b90e0a382a22ac5d508a602342e787ab0c7618b422a863f23521b646b48d6f0f2e1c146b3463f88a60b342e7844f074a141c31f866f87aa0f6c09d843b0f36110231fc003011a145c16683d507be040c01580190a9a38f425c84bb0f361e3c7128d311be20d542dc817117350e963d5863b0c5a1b62166c7ab0c7618b42e7844f08a60b3436c84fe859b040c0e5863b0f5618b436f853104823862081c7f7020509c61f0866e820717cc31d862d02060e94094c2cd0dad040e31f84810032009c094863f004e0084081808d23a61afc4bb8a0904e21bb435e46bf8042009c08186e90d7a080e07c82028d7b02347964129883e221c97c80eb0f2a04a4306800c8c7f0fdc24086bd0276185c3008f63060618b49778cc30c761b6c5878241011a474c31a863f0eee00244eb89cd0eae26f235ec3f711a2008400c802722f202a408483db227e18340a285bb077e0292355c5b702e10d462f4855302be4c4a006c00d06a107be0f78a368d4314942958a5c8d3b17fc3a18171035d1a5e846907d090e421233cce970cf23a7a349c3f10d2352d43e846878fd245da342c7eb0c2d19e62438eb28c8f16ec1424241848227cc3638a78811b50ac04686468ce3487c2c493348cdf000c15045d38ba615ca335c3c3161919a623b952e8ca723443cd8cf88ac7158c413465187ee33e43cc88d083eb0bcc0fa464f8fe63d8a323c26f039518761db935c84df09bc309c1b9037e262a137c7ed0afe10849b2802b0042061c30987ad0c7600ac31f802707ee45e4468843f06020eec13791828c2710843b483b507220f443f6863b0c6a1da48de83b50bee486c1c9457f837a06e44a4457d891e3a3a288c0f12915142e236851889bf06dc4d544b3916e182a22fc5fd227d0f3621283b50ed251bc2fb43a589ae00aca52948e8567149c262857c83970acc0e58a19134612cc52883f71fea28b4189839d074a1fcc3f68a91152e3adca3a8a810b5e2a1a1d2c4b314a2117c05443a38f2a02a20e5c4b314a2) (ReplayFast.packedGroup 6 0xe5e118836286ff016c1bf838b84623dc4312929b01950dfe6cd8ded07b60f7c1c68dc706c30d9c0cc8b6c85df044c08d8d671a960bbc49543459a96098c711434180be5472177c62702410ac615884970922349a158c5a91a550a2e001864d0c9236da104c8a5041109c61628e171a5a123470542619bb637642458dd6843703c456142159aca122c6b142039b8e370c2458dc4835f0b7c1c583608197032c70b408180060f841ea829f04c609c202dc79b0071016637686e9192d00e601c80811c5500e602c878b0072385402d8d711a6d016e721805900b606bc101823506fe39ca0d7c059007238543ff81af05dd080e01c8e151ba201c402c80031b761ec41f083d51bca080c3868e3d042a381c38b8e210146354c14f82b12366098426a883d00f20d0210ac071000636ec32692951c82443414588f7029e468410a8d8a840700e470a84870916381c71084b10e2638da02dce430072385402c80031b760f841ea85d507b60f7c2ec8da50b56164c02d8dd1072e23a41b6848709162fcc7038e21048e12c46f282a11c6e09e4623405b8072385402c823500e6302c05284870096381a01cc059068a016c02c82850072388424b8d3700ea012c0528247040500e602d91a51c7a00e43d887ab0e0a20bc71b403989ea00e210ac0031b7643ec3ca8e4080b7016c14242038e2e379202dce0700b202047158495092234dc710887d1c7a016c0d7c2470c49028e09c941e81031e7402c405b8e1a379202ccdf7014634dc02d80811c5601640d780031b76193401a848f24ba23dc8d0821480b3000c6dd80811c56193402d80591bee028c69b8e430ce6080c94d8e15091e4edc92e819b034223d46d28d8b23de053c2b4935084070204721879f1c5637dc0018dbb014634dc6e8825525ba052c42584952342381c8f192b51b150206227800d00b601646fb80031b76028c69b80350f620f7c2ec87931c824a6441e86ff25ba37440e986892296226a02dc05b0102385449c869507b60f7ca8093748103003402d81d3014637dc0018dbb0f620f843d783d507be020471586890c86080c32d865d0cb2537c1198e41145238dc6f282a1066609e461b421588b6078a040c0031b76028c69b8df703464eda02dc35f1bee000c6dd80a31a6e00d41ed83df1ba20e3c1c68853042901666fb80031b76028c69b803507b60f7c02c835f00b602046e8838d00fe085670a8b2f1096468494c8e410ef6116ca2e8e2a810301640518d370f621ebc10880810436385490e82031ae238aa101cdf7000636ec05183d507be196c32e94df1c8228a41998be080b70f6c1ef838f00fa0e4202ccdf7014634dc3d887af0baa176402c808100fa38546d2819b00b6390c2d5836b0b262fcc66082151452123c90e865d1c55016e0408e151a6e000c6dd8787276e38aa02cc0591c86016c0d7c0891c29016e6e8868100b2390c6fb80031b76028c69b80350f5e1eb43be8e41253220f437f800f0fae369403b85a71ade1ddc15d868b1c7901666e880591bee000c6dd80a31a6e00d43d887ad2446212c8d092991c82016c03b807f1ade38540d78517029638f49b5825480b737dc0018dbb014634dc01a8dd100b2488c42591a12532390442892851b4a016c0cd8087035e385403d80f11add06be95b8a28814737dc1f085d507b60f7c2ec80a31bca06bc037807300ea01c46b782d31ba238546d2838d055e0d9c1018e430b56164c63d41af9bee0f541ed85cf07be10f422e84510f0e0e3c1c8823925064c9402281ae88bb000c6dd83330f263902228c43d000637dc1ea85cf07be17643c98e4106aa1144992890b1b16381c2c78be488a300343c38e430f620f7c2ec82392296282c6e8443d9bee028c6f28e2b087a0e542288e1488b7000c6dd83330efa3902228c4510e2e388221ece2b000636ec6fb80a307aa0f6c21e83df1c861e7c94a8e0708b611741c8845f1e02385423ac6952a01117e0018dbb064e0cc46c580470b12491a22ed2951c0e000c6dd8de507c21ebc1ea87ab08be362c023858908ba0c9c3a681710cc2053c71b82a11b4a09e41b58c4307422d1a22ec00308ba36ea22fc0031b760cc422ecf012536385222dce43000636ec6fb80a307aa0f6c1ef8dd104a20e3c1b493251b160d4c1988bdc88a311448d088f72a561c4c70384b11c6d11460018dbb1fd6478c6a98d8b02724c42101c00317961e1c91c40a388be028c1258e2b08b637442288203027a37dc0018dbb07b60f7c9888d8b23c620f437f845d1b4a402400a804b1c0e121c70a83950b4a0e3c0c5445f8146092c715845b1ba211446fb80031b760f541ef801d002201d40388e151b4a121c46f8e0710964adc8d0835523c6362c229c58702e1028e051806f00e235bc0d88da48147080c09e83d50b9e4e2c22980a288b7080c09e83d50b9e51549df8453808e06ba228c203027a37dc0018dbb07aa0f7c2288dd104624efc0238d8b06a64a32228c203027a37dc0ff84531c56092c22844539bee000c6dd864d0cee1a6c47b88f523421bfc8f1845d1b1636941d2c0472011080e6fb80031b760e941018e2b0c9a114c72186730d3623dc47a91a10dfe478c6c584551ba219f49488e150eb6369222ac07304624c92229ce2108a637447b8870b1c79114e0018dbb0c9a19dc34d88f711ea468437f91e308ba)) (q (ReplayFast.packedGroup 6 0x4f428481ac8233080c00183df07aa016c1aa8039001e00d414280890c2a0f6c3ea838d02321e0c6d18df51b9e052c177420380060f7c1ea805b06aa00e40078035050a022430a869907b6173c12a8783071e019c08c81ab02b3161c79e411980060f7c1ea835501962f740ac80650b0e4f0446140cb94c2032c6df406787be0f6c1c78699000609541ea83551bea373c0a5811917ba0de403341199a6a123c709408982320de43c7811907b60f7c1c680890d32080c6df8dcf1b8a363424b836b1a4201d410a420382320f6c1ef838d01121a6410182b100ea085453080671be9085600183df07aa0d541ed838d0b9e0824032932526220984128420380060f7c1ea835507b60e34044820314c2082403280550b0e230c8f481710c4e00749e0847f262209542d9815884132f745b68251036a06dc57283031939080e00183df07aa0d546fa8da302960d820accbf5037a2ae20a5c0031bea36e41998e3e82331a641ed87ab0f5a0f7c10182c50412012c3c1838f02b20e5c3c182c50d32082402585db0b9e1eac3d682c70232028409b83030ff216dc8db850508c5046600183df07aa0b1434c8209252a0d5400e806f0126085421e814b00ca122c08c8de91c260da457242c787aa0b142e780a704c304dc0d64159858a1a64104804b0406000c1f083d507b6094421d8261014a01bc10a82d3055e2f340db8b2c806b0a1401a803900b6003c94d869907aa173c3d587ad02b20b1c16286690c2a1fe4214833500aa161c23184f703590cd60018335091e37a46d78d7d0346491219ac0031a3e349468d8331833e4912163c3db07be01cc11883310faa189410441af8006176c2ea85cf0bb236b424391d082b3056401a8039001e4a6c34c87b10f5a0b1c30a85b704c20824a1491fd0cc606ba163c3d500b60f6c21d834482b300e402d800f25361eac3d682c50c2a16143fc40358072003c94d81d30d320f842ed83d50f561eb41ef85d9006a0b1c22780730462515499280b902b20d4c19a4159801a1f540258158889f00e4007929b07aa1eac3d68353058a0a121a9c6150ff2194c2a640358072016c94d83d507b61eac3d6803508760d4c3fc800307be0f5402d80390f1e0d5400787ab0c2a16cc2db82c5166a302c6048be106a2303a1c5c55306ff17a4989435387b6016c1ea843b006a00e4007929b0d3201cc3d587ad0ff21854052804b066b0824142403580b6003c106833507c20f6c16c8699000609641ea85cf006a4c4409581ac868b00e43d587ad0ff10cd600687af0f62074c10783350c850cde0258462866b1eb48a743319e060e4410e42f1a8da24a2177c36717b909c60238396829738746f58d99257235fa07ace11066637a2065c36b1b19021e04386c50d8630e2043ccb10d8e30fa040cde70666380a007c00f0f2e00e2032c00300ca36ac6db83351ae501969008333066e35e202fc6890472505a007c05b00720194007803587aa173c0d5400f810e003c001803504a20f5402380730b9e028402f8081014606b2040cdfd1bb637b421683db07aa10ec0018db507c2176c2e78e17010204ac6a5829f0a0209dc26d8c4c8103359c142820912721694178405f9bb637b421683db07aa10ec0018db507be020495a835500be30d2043c0031bda003c01a88dd04a201cc0018db50662360402380a1010e04ac0518d6701ea053c178408787aa173c0d64035800636d46f68ddb07aa0f6c1ef843b085a1e3c1aa8e2706662f7a007c0031b6a37b46ed83d507be34b412c80350f1e0d54713833325322f8441e86ff001e021c94d8668810f376c0018db501022eec02fc27904ee0d12007cd2d1bda1ec43d68dc700be488c33d8e291c4a032c3458e0b2a8e003a032c00d000636d402d8ded00721ec43d783db0f5a0f7c1bf8d2d006a019412a8dc700be021c13880cb1c520e3c1b4922313762fe442591a12532389c0a586430d1a1ba4712414b8f562fdc0018db5006a191433081e10d8a388a065cdc7000636d401a8ded10a6366c0cd83670ef2063c71340878072016c1bf80651b8e000c12a8ded07b60f7c0a58e29010e214c6cd838d24c5021e02d8ded00720dfc0328dc7000609540a58e290f5a304416f87cd0f621eb48aa80ca80cb0a146f68d2d06a6366c0cd80031b6a0f541ed87ab0f5a0f7c1388695010e37f42498e17125618543c780650ff2359c1aa8e270606044c1998aa2810f074c30f8ded1b36066c02e80031b6a00d41ed83df0cce389c94c8845250a021c1778e17022e359c9dd82c708f50d4e23a8ded04e234b41a9838a84e3000c6da8d2d006a1eac3d682710c2a1e3c3fc8e27034610a419991dd25310d4e00183d507be113c1a992b506aa10f602a845286a7000c6da8ded07aa0f7c1a9843c889f000c6da8ded07aa0c6c0a7843d96e236021c5c66905090dfe02d803906fe0e2c0018db51bda0f6c3d587ad07be371c1cb8015008e012c6c08dfd1dca20f437f843d2832169c714922300da1d6c705443d9b8e0f6c1ef835f071e2cbc4298e0a872f01c405280a106061fe42d9945303110dfe0018db500b637b401c83d507be366c1bf832706aa0d4c95a80471bfa0e5c32b80431b8e01a40f1883d0dfe488c3bc8e2886ff366c0018db500b637b41bf83330662389c6c08047087a028409881b11acd10f6023801d1fa9) (q (ReplayFast.packedGroup 6 0x10844ea833b07aa107c4db84df0676152c4dc44df86760f5420e89ba86770cec3d983d5083e1074210863d0c6e18bc26f89dd146627e4281c6fb0b0a1b649b744df8a060cec26f83d5083e107421084070316181c29e82e313b627ac1f7926d0bca247a29ec3d5083e18ec50045038676137c1ea841f083a1084203863d0c6e062c1df86fb11ba1a6435286070a06276450089fd0bca14f2303ca93143a187c4fa45038c7a18bc3d986d90c26181c281936c8c0f0c4c303461389421bac83c878d20ed181e3d186068a970cec30983d48a7b14f4362911a86770f54210854b15320f54210841f140e27d412e8a1d07da137c1718421083a28cc4d6839d02ea00a400f81850626101c6c7888110de50cc19d45d59e0e3c341b68ee68a970f5420f85d5140a107c4bf81b90a9628022ead4ad0f4a1752312c6f301f22bc22eac3d5083a101c0c5862d0baa52a4312462d831618d450a46258c4a27aa2eaca2b0372260a26fc3d5083e107421084df0baa27c454c8a1b145e28140e7c3ed039d17562ea83d5084218b40dc89ac8c5b17541ea862d083e18ee0dc897e8c5b49b42ea862d0c6b06e44c0462d837a24ec89387a307aa107431689dd12ae4b6c9778a248c5b24ec1ea84070626525c312c1b912f5073e18981ce8c3f0fc43d18a33140e0c4c019825d23f1184e18987a3080e181ea4b94ac8bab137c0c583d5083e107421089eb152628ac5008a15151a0c4c1f781ce89bf1ccc26343d587aa0efc2ea818b139e06e44bc43d589be0f5421d45db877223722d3c5a713e21b0c4f345d589be0f542d4c3bb087512860e981d10941169e36286c714e916163628a2e89bb3fc482182771d99088e54686c513d5062e2bf854b0b6e088c3fb818b1302269c4ca87370bd225e41df94cd10920b7c17b82fd128a25fc4bd825d09fe49dc26e87bc8447005c00f82230b760292111c7f7002e007c42485bb0141062e00b857f0fee007c2dd82230b6e005c01481710b66062c3ce858502233cbc0888199033e39320c5c57f03160efca6a418b803e152c2db8017005205c42d985a7031618bc320874d13a6271c4dc89cb02be1cdc0bb8f348b4f152c2bf85b70b661fdc7b183f513a6271c4dc89cb27e226ca2c9d4e5274e0a7a2c2c01f0052061a2bfc57f036e16122c7c931126a216c408945b079210ba2c2c57f24a6152c4ac8a0d14a6330c4ef86c50b6e16cc51f88b5148915fe9298945130e15fc3f589ad081e152c4d389810c7a18bc00b80290c820744661897b0db213fc17485b70e9a05c44ca873706b633fc7b0457f8a96330c2db897b134e26043178017005219043a68171132a06a439b898f29a21b2488745698b7615222a7c63d0c5e445c20086d729c90dc63ab83708a9716dc014948e8a1f131495742dda8fa0b72284c7ab080a451a281c6c5143513fe36289a689bf0fdc8a344dd8176459c4c7437186260dc226dc5272181136610591b8897f2c4c56586c315a112e625c8e651f36068479844b9897239540cd8f44897306540c98e8482db0b640b682d2894309444d9447b8f4617a441344778a5e11b428f44758c061a1222fc2e123ed11762b8815b24e9016e02d87de88b703e47934243877e090a229c023003a0ac2228d419002a4022074c26505a64514074829e889f11b42cb44438c061fbc21087de88531aec8eb43618bfe4b8490f836129750f7e30185f10fbe016c3f043db851a0a6c1f143978c06041a1b3c36b06ce409a1cacf9306d23df20a6c12312d1013601b849302990036057804d00190e36037812b2621046631883b1063218cc313811886c3100c99f890522de1b3401f405b8d1645bc357805a86a71da49e6434580f6464a19ac6af0d1a00fa199c50312320012198c5ef0a86185a177c3f926f90b1e0979242858b01449ed84690cce1f22063c6b10166134a006c00d018d0ac6006940a851f00349f3428b801a530a138c00d27f50986006828e84330034a234215801a4f42104c00d2805059600681648407003477f41fb801a4fca0f4c00d27c506be006909882db003499d414b801a4ee208cc00d043103d600693ae8197003439f408b801a05b2044c00d23c10206006914a80cf00349124065801a484a02dc00d088500fe0068642805b003401640398c0a1d9c3ed4035809207ea007c03900b6003c34c8035050a1e0c3c78119007e01946fa8ccd06f20e5403a8da31b9e0d9c10a40658f06019a01fc03900b6003c01a8285023200fc04480650102349424a8de68103016c007803500720a140448615023200fc032847707be000c1ea83550a9a0f542e781ad07be0f6c3a7838f0c2a14841f087ab0f5a4f04097813b05a610eca2c94e70c16225c47180cb22462fe49368bca80cb0f542e78c75014d00fe14580890c2a1a6400183db0f561eb41ef825504a204f43c1854f0ff20e3c26a8429029602040328dab1be635e46f3803f21f6458c04540818d32000c12a808904a204f430a87830f561eb43fc842902960f7c1ed838f07aa0d541389311019601d410481af01ea121c040406580060f7c1ea83550b9e17642c78065040635cc6ba8d871af6010c1b481e88407000c0cf92451b4e36b46db8369193d052e0018df51b72333403a93110662362208cc03900b6003c01a82850112185434c800307aa173c101811904a2) (ReplayFast.packedGroup 6 0xa9c19d801f0052137c4ef8a530d8a41d41b3854b0846261c0c28a2102ea3f2a1cac0e10a82051a158c0ff05610cee07f854f06750ac61d48508854f0a9c4df81b712f10a9e153894b036a25e2153c0ff0676191c2c9418b802e007c012818b0f261e741584223886253041ea412d87fa4f0207fc2230c7a18dc07f812d05f61bf418083030c5e26cc4db86ed0c761b6434a89d2844718f431b80ff025a0bec37e8301060618bc21b84330c761b644e989b3136e1b143768e2d228d04062138100825b0e5409682230c7a18dc00f802509fe1bf44fd81090fd60a9a27fc223084e0e543d6801703aa007c0128100872b04b407f839505f226fa1cac12d01fe15fc4ef8a4d0a620b7c31e8637003e009437e89fb021203e437685850b8204ec8ae8a52851f1b141474349880a195a153c6ed06910a3e29885e5225504b60db8223054e1eb407f863d0c6e005c0ea801f005200942f9818b1c620ff414791352782109c09d812d131e1bf42ed897e854f53044cf422381fe0b7c2b982a7081e15fc1ca897b0ba6088c8d886c709fe4ce44c745d381fe15fc4bd82df0c26062c27f83fd278218b21cac2a70ae64eb44a1881128fa1ba407f857f081e0b7c31e862f002e00a40e282230c26062c2f986d9298e38c41fe9135085e4f0409b81a30b4e3ad2153c57301fe0b7c374920b127624fc89389070ba62934298871b0d760a9c4ef86c50d8e294c51c84050bfe19ec07083948ba7184c0c58a530afe0ff44ef93c125b628e2111c0ff0afe15cca3e82df0c7a18dc317864113de1ba41119339268a29ba111c63d0c5e1b643fc8223221515fe2bf82a68ae729640db89ac83c302b40f044358ae6174c87a84951d550a9e0ea81d101be0a9a218d4c114990d1e1f892db0d923dd2145c5e51c66167a080c28b031503fe080834701fe06d44d342dd921e1772080c3470202494a0e9c4270c3d04061fb84350862007c01286490202074c0ea82dc886b10c41a3863d0c6e18bc32093dd086a192431e86370df603bc8a386ed1ad510d621a81bd140110d63fb843f037a1a7409144318c8218bc31e8637083e4f74210860708660d1c07f843105fa1b6421a46958d8a442a21ac435140e4c9c4ec443581de3cb479586eb0d8a27d2218c6410c5e18f431b841f27ba10843038433068e275421880ef0dd63cb2218c1b512fd0d1e34a869b12b210c421a83468d3b0eec0c5469b8d2a0e6407f82df081a25bc1f5842f111e449c4b783eb161a258c88b894f0d8a00cca4d89690bd22594718818a8d2b1a1434a843708660d1e4a580ff12de18f431b862f05ee0bf44a886d9129e1b143249147068e25ca34ac0ff12de1e8c31e86370c5e074c320869507e610fc303841d0842107c4ab897327ba2544375903b1e5a4274104894b07e20bf44a7469581fe25bc3d1863d0c5e07444aa83ef12960bdc17e89510db2253c12e86c5031625a4019909b203e24a4194841711011a164ac81b712890a9e20082a687131fc46ac438587120e141f146818c721b6a2e3c5eb098a171a33ec0b309da23ba33dc40529d10d8e0248362856717ac36182b30f7519de30287670fca109c3ef42cd859a3b2a10cc3b10431153e323854e87b7000c1ed4243883e090a1e6c7ed0799047e248811e8cd30e74a3a44a785c619a2229c01508a50d961d8836483f70f640fd43538fd60d4a063c4f1018d00d632f8034878f1b3c35c432d894e21f215dc0031b5109fe1f6832c84eb09fc13a420985762022072c0e504110af61e382bc8cdf0fb4a32421988460862334c3f1280907a61d881e88ccf38c4a6c433d80060cf21f0c3b5224107ee1f081fa84df0c84398405b8fd2016c13746578fca0f2a329c4210fda4d921efc7e707bd191e0ea81d70752191a324c1d503ae1eb421083e28c8f1eaca44459387ea164a321c42707c50a5620082948c0f18f431b84212455164e31e862f03aa07442c941e1807647940f043a98c76181c4df83a9079e03fc31e862f0bfe438c9e086db0a061f2231fc3132345181e07f90e309be06fc303404d8cae01321d4c3cf075118ee3f983f90751181e30989ce875303fc31e862f075103fe07f86070c2625a2303c0ff0372251207fc0ff0c26042c303463587360c4ca51414d87620d5207fc6130a1206f4085841f01fe18f431b84210df628040a68a9301de10cc17386eb1e150e5683183948c5b26b49a1898e8c3f180c3f045818abe1602309d2a70315181e30381bf037a2562303ca4d037625a22edc0f90dda149c78f458593f6293407c86ed0a623c7a2bfc63d0c5e438c88b86d689b30ebc26c454b83a6075416f836728fa0b5229ec57f0ff1140e3c6879111b9137e00b801f004a137c1de88dd0f260ac226fc33b0afe06dc42f44a186263ada1eac1b7133d0ee60b9859686eb17fc1ba4395802e00a434e436786ce276417489fa86cf0b8c17289de8677075c0e883d5079e0cec1dd835506ce3b242ed436786760eec054836707aa0f3c19d81d703a20eec1aa841f0f1a128417189b686cf0f5420e833b079e075c0e883bb06aa0e541dc81d306ce1de40544395803e00a40c2436789be0d9c1ca8f8486cf0db41b3902089bf41141b38f9287730f541e7833b03ae074420e89dd13760ee41aa841f13f21084519863d0c6e18bc3a2850286770cec4d9833b07aa)))) (q (q (ReplayFast.packedGroup 6 0x6422487e5152a2a2c29c80270b5e2a0a013c5e3088e112c01394a709c9009e223844d115e2314013444989aa10142ff801925c2487c1e586bb0e6601040a5800703af06fc542414b89aa122400c8447089a112c54a8a83021b15bc29c810d118d001e39d86610c46111c003862108921d9c01c81d70296429c81587592656248483d887b06d24a72281c449089614c428c44ff8a66182a24cc0190bca17ac53844898032122453f85e714e112262f085e314d510ce0df8a548863111c226844b0bc215d21b3c7f30245021600c808513420d9c2f085e30bca265c4c889a9294a262499c81c7128d0d9e00c89a1089211341b3874f0b2a203447384890c150d9e21889a906ce26bc3f2849886cf00644d087a508661fcc1b3898888671014223844d0896487c1e587330866265a24cc0191342126421084df837e262224cd2e10d7610142ff80191342111c224844b0fba1b8c2448519117206f445681ad128e138c07089908913006429889a0886310c44c287a3089a1124244817d0b2d10c621889af003226840df898907ee5202244c44d08964d52218c0191342112422586e90a6212cc28c43678a621262042c1b9010a006453f8367152a06dc0bb8431149e232c24481b512d512262fc925902b6459405d83f7084200647188a17297e4f044f68a7109122a3c3f4901b243e45bc22083990e661aec16f887089131e8c2e043d581024c021b3c7a50bf200640db81770862140c527880d22ca24f40da896b01c229c42f58a8f003252949d68a4e858b10142ff82c506ea015477a84690cc619ea042c1b708621224465858b010a006422381b9152a293c54793350fd2056c90f873307a9021624481770032164c0dc81b50bce2a3c4b5933914e1006604285b30b0a13fc00c8a8b088610842df401989fe0d9c04284df0892112c2d385f3090249641fb80bb02b6006453d93c112ea03c45cb8177135d0066223844d089600622d3c3670b4e02122dfc78b25f1169e8e985a7088513fe27f83670892112c2df88c122e6176a2dfc3670892112c2df88cf101e176a2dfc4df0bd2177c2df8585010a111c22684490b2a1d5c2fd800b0e660f540ad92588bf74c2451845858fee02121b3c4df06ce17a42f380850b7616145328a770902038429789708b0b0214005873306ce177c26f85e70b6616ec223925902b60f5446088c90b0a29b421889908b0b4ce429a852d12bd0d9e2dd852d06ce299c27fc5f309fd0d9e2d985bb0a5a297c042912908860d9c53244ff810a137c223844d24b2056c2b8858511810d9e3d1874f06cd021627f8085131110de21b8a548b4f1b8c3a785fa8b0b113422587a51109021626f84ff0b7628d4223844d0b4e181c46588cf0b1622a42b885e70bd2295421b85850109181e2d984ff0862291a2d3c5f309be13fc0ad815f24ea283a26fc4ff09be169a2fdc44d0892112c28c8b4b0b290d9e226844906cd137e26f83f70b6e2a0c22187ef0842404a2e9c60d0be6496424087ad23a619f41c044df8ba613fc2dd84df1469176e37485188ba716fc2e9841b0fee0fdc7b185b70862289c40687572661174e2db89968b8317ac28145bf8b6616ec26f8a5e8b4f16dc52045938f4a140a00cc5e709ca00642b8458589fe16ec2978a3489bf1124225852d09bd140e22684490a0515fe99b87e7265d13fe0db84fe8a7b1c9c2cb44ff89fe14f44c885430bde16ec4c684750a5a12644d7457780a2224227fc1bb036e251a24cc449089613fa232d2732326189c008846486cf0d9c9614085888e112404284988aeb4a3c2b8453d881a123c293853d0aea06dc4d44575880a149c2dd844708921fc42b295110e764b8458387330cc21aec85481d70aea040c01c8efa8aeb2a0c223844d0896179c27180190add14f6223844b0a79123e224844b0a4e123c8ac41d1884e07422b9cb0d293a24a22a7c2e50a970fac29386ed123914f61f585eb0d86469a284c5271cb9140e1b388cb0b2d13fe24793ac89bf482c247c6e911751226226844b08f6232c218443794764ce44ad443391fe235a218c44d089205dc2cb43df87e648521eac5750b7e15da1d4c3a9217a122486f43a9892a123c854436788961134413436388464d3a1b0c07b12590ceea769426859b5384166433585a202bc9ff42b189ea532a153c3e92a15005e21083f90bf6005a135c26b0171034e014817101a652aa138c05328c5098621382f522a508ae871933900f24b82111c7eb0205087e374910a8433244c0f14215825650920f4c22b06c5016e33086b10059005e00b805a801b005c00641d7802e0cd20eac01706c1074600b83de8233005c08c41cb802e072a068c01701a102ae00b80aa8317005c1384101802e098207fc017043103d600b821481cb005c07240cb802e07a2045c01701e9022600b80ca8103005c0454069802e022201fc017010100b600b803e8053005c016402580d24b2a00fc427084a087a00bc2b1004a03fc0ea81d103ae0a5431e86370c5e005c00f81010db200a42a2854308ca169c8c8904f20b20a14243818b20d100a601481010be611d2080c33b04450096014833b044603fc0ea81d103ae0a543d6833b002e007c012810106cd075e19d92530d0900a6153833b01fe075c0e882b1005214f41fe83bd0a060d52014c62f0c7a03fc2a782b10db2) (q (ReplayFast.packedGroup 6 0x45448a792d300c90c9620f82652882476400e83248c3f0a94332829e8307085c0c1930a8c271e0c2d54607809645aa2fdd0f50e0a43f22f0c2450545176e3d682650c851756361949a80ef01dc8c241ab880206aa2e9c6b5016e134a2e0c6d50d9e00b22dfc5e50bc22c6a1abc78f0f360d5a2bec0032839047e57e811f0afa427a2c5c58b170a0e6c5bc458b873e0e8465243a9875219e2214d117037a164c2df860905e6107c329814b05de53742c581b908362acc1f784288b7f18240de85a70b7e445c2c985e30ca60eec26b94dd083206e455985390d8649b43758fbd1276536c16f912703ca44743da873329d916fe0de85a70b16445c2c986090ca653742df87f30f5202a41df94da8b7f06e42b88ab28b4f06e4550459383722aaa2c5c1b91545071620b80f9038912a614f82a30cb212a22b8c3ef296d12861ce84a089e31ee49364499837a048a10ec2090fe615ba0fcc34304fa19ec315868081df08242ff856f07f21fcc077821d265607e210ec209266a15bc26b94a5291e054c2ff87ab2a1a459407794eb09e2177427c85850fe6039c12183bf2906406c0de8123072e16ec0788059262215c40938e4881df15bc10483f90fe63d8c0c485ff22ca543426b9335294a1614a47921f01ce221c14b948301520efc3bf8499043a2f545f980ef0ba9161600e801102e115d60c98f488ae301640838f1e8adf039c0dd80e7036a2e32294c6e91cb9140e18f8028820310143f2921f0da2040439d80f50eca541a27fc75f01e913a6202943f0cae05c2272c6ed24b5137e2119302864b4544192449985ce2f52247c62b1ce112262f485eb1a011176374828e88ab4984480444da29a167a148c38d000d0a26144829107c5112e36186c518b1082610480e7036a2ec2224c5e929350f6e3719340841308240dd80e6800f001c46c438d800e2012079c0f30dda1122104c3db04122e34140c243167508261ed8209171a039c5b2838d01de2ecc17386eb089244c45d1825d05011126361853b05ce247438d83c5078644ba223c3f127b110de36185eb0a5222ac4589123126219ac8ac44338e661ed2218d2b311863fe21edc1b501cd0c8637680f306f909fe89387a304fe47d2147c3f1051d0a0688b8b508413082407381b5175d08260de80e6838710843f6931681d3451414f80e906420f6a073c1c3155e06dc0dc8b01163e12041fb80bb071a2c8c3d2841b01ce2c843fa87a9159a2c3c35d87f503860b7c9538f6315d62bdc18983ed05022afc12e8208871b21b424085f30f5a180c8e98443106219f42e9872d0bb9082617b8adc81cf2abc0db8b0107ee06e458f87f71ec62bdc0c4817504120e641dd8aeb06263adc07342098fee0fdc7b18af70f4621b424081c325f23e8420f81a315ba2afc73685bb05fa11541c68acd1f063bb41f882088853482458641c383862c040db8aae857f103c01341c383861fdc05483bf157d0a9e21083f71dc5075e2108686838f1cdc39541c58de6149477941c3963e06e455741c188421fbc2df844282970bcc086c3bb2441039e2db8b1681ab1fdc7b14085805a15649f640418dda105c15f4027a93e0a9a00bc405010a2c1c00b8374803303540738028800f001c00c8027037201040de89468083137c2f287a5089a112c977888511c6440c4c84027800e006401380410f4a4cd40ad81b9086252944cb4041803206e44d44027803210cc0038019004e01040e381c52672251a042c055256a46dc33d40418f4a113422580850082178c7b5860a810b1494020c1c51321009e00c80411476178c2028447089614e4013860b14822394456842909c5010626a89890032070c21b4019800e00644d08019010a2a3c0db8a4f021a27b43d28019088e113422581b512d64bbc53884990d92221445584e90176459497d85f902b60102086c019036e293c3d29117036a25aca5f80df260e0102042c019010a293c20781c112d64ce42478a70810b4cd40ad87a5003206d44b592ef294a010600c8447089a112c53f84890ae9005e9ed867a800f021400c8007002e0104086814b150a194c527414b829606e44cd414b8ca617943d1844d0896221447189290c1600cc29c89e1222e28ea086ca890ca62952020c1bf003206dc4d04017810a001c54d804114f6005c0868974802f006454a85e50f46111c226844b002e296c46a88d7116223140a5916525f617e40ad85711505052e00c8a950bca111c22580bb01be13a436489f6808302145458007153616bc020410d935e00640e18a94808317f400c8a950bca111c2268a83021a1cdc50f8041125e231422e410d9506006454a85e5088e11342b788c5125e010600c8a950066445c4fb4007800e1f942728017803206fc54a40078082101400c8447089a487c1e58733000e2a5453d8a830bc215bc2c588e5002e296c97784ff12e9005e00c8a95038e4ce44ba40078032005c0eb921f25c210141e585ff000e4f6c8ae4017880a0f2c0208019029604342f08489150a005c527410d880a0f2c0a5921f0e660064223844d0ade23048b9810d0072194c3718503149d043600c810d1509052e5358a7d1482005e3028016821b291c53692ef037a259a020c4050bfe0064223844d0896135422484e525c2487c1e586bb0e660104244814b000e2a140868a7c89cb1fcc3f28a5a8893) (ReplayFast.packedGroup 6 0x2e02130c11d000e0d9c558411d800e02c4197800701622e945b386ed0a4e131418083f5023a10ec1df8b3c823b101c2108bb7018303e472e40b1800e2e945a986c7023a2ac4091853b01820bac0588bb70dd2511438d83c90786240a058c7e9016104761308bb7174a2d4c36380070a4e1ba408e8bb50bd60fc439a912a823b001c974811c84c3047400387ed0e5904765d28b6716a603de29386e081871fa408e4007818603dc00382f5171e2e9420080df21c615ac0d3914508e21b5c2e489290c721abc891840d04c245645db426185ea03a42398261238a0e1c19f40f781862e3c5b382e5000e2e94871854b1769001e5c78ba516a61b1c17484e9000e030e9168ab0816316345da400781622e3c5a983e905d22e94363899d098a149c31a8bb508e217ac449891d125224c437186e50dce45cc45889070c36126c2718baf018602fc38f85570aaa0a44003851b01ee0e3231ac7e50e9913a69a18bb681632d9c5c78b5307d22e9436380b10ebe2eda058cb5316ce2e3c5d286c7016211c449889070c9102c63d68b6707d250fc202915d173a4cd43f292e1243e2ddc05d84e902b602c439992e7105a216421288730c6a2e023afd4b710ae529c5da475d97061d5c5d8475b8d762c3a045c42304160edc045947e8eb3467c59845c79076171a3aad23f2a411d4e0e581ac8ea30bd48a2474d884e101499a8b9d04560754274815125a51d2e3fa8f288e8f11645b1473f880a15940e88b8b22ba16cc5c985e701762e3426285270f4a4ac239cc569266d0f2e3f883ca85db0ba41768a9e8e6b0b8c5b3824316791cc642491c288e710042ed4471976a4f4c5c7429188e211cc148472f927a203489d434b811a491a08ec42106960472396c3f711a11cae8de834f0d7a0d9234ec3f31ec50dde43c913a81d71a7407542e785ce2b1a08ec3f708421eb43f492e1266a4574794901b04564b5c058811d07c60ddc397472787ea3f42392d2650ad51bc618092f68bef0fd418087ed0bed1b56923947302e11b3641681708c9f0fe4327421785f2085c049824e865f0cf412186c885df0bbc19781b9037e2e22197c2ef0b260cbc20f82fb0da919de553858d1721158e0f582588a4b02740a3449d87de1272177c32f05de19dc19782ef037e06e42b186090a4a2e4430d86f50dae4d8c5a445638ca60bbe0df81b90ac60bbc3048b9321c645743788b4885df158c0dc82ef08521b44366915d0de31b1c342c0bb0de10bbe197841f0ac60bec1774563837e06e4342860917262e443908b91297e158c5c5472195922d22342c1bd03721a1421486d10d9a2b245594685865e107c0dc82fb25ee090c1dd86c90d0a2cfc8ba8703a4624b6a342cb5716aa2d141f7923116190f2e20285ff22ba2e7499a83cb0d091b5e20080df05ea451436b87018802099406f861e81d3099414a40d38846100413280df05ea032c14a80e9034e000c02980fd105a034a37dc0fb01fa00a2074c4230802099406f82f501d20082281c0fb01fa140a36ad1790f364bda364c2fb04ca1b2219ec0df0679127620a80ed124d0cbe1978653093912ce29c86d510ba4b9a24ec4b30df612740dc8b608df712cc0dc8ba8893b12cc24e8593837a164a24ec1b9096612748718b4d0ddf097437582e30c4303e4898449d837212cc19781f5174e49b449d912700662d3418080df297e4bec5d0859f16e6127435d87b50e660eec3108b36896712cc37781b916d51bbe25986ef0b4f06f42d346ef896606e4377915d21c602ec5a186c70de3482c445874a8ddf12cc0dc8b690dde2b245a146ef837212cc5b494bf16c6158e36185390f4a178c262920b127622b489385628dc30b8c5be46df8dda2d7a259c1b90a72178c07c84b30d291b562f18cac8da306f454f46cd837a5372364c3f701be0a5489692fa8d830fd41808ff48d7f01f40c246bd8d1e4ff235cc6c30d8e2d52350c30322391a761eb942e8d372e7c22c8bac8d2b136c37486ed16d519f61f483eb18b91926293867c8c4703c432445c78f46171a173c2ed05cd15f638a8622869b0d342be43df883a0f7a1b8c41506e1070e1f981c2842b01bc10a44d98846136208cc42302310cf644f8265083e0bcc1fa833c84eb1e8c13a458f87d2163a072c29d01c90dc60bc83708d0f16148c285aa8a6714cc55545758816103c649432f8a620cba292c5251711158e8ab856323e50ebe06f93d684270bfc1d781e52372084c2ba467d8dda1b1c33e432f837e0cba22fc3e908bd1a1648a94eb02e10cbe19781b9298a2d7407c8b890dda12cc26d432f865e06e40e2432f8f561f9430280390bfe457499a8b9d065e50f427441c597122d740e28b928d030ff40b581a68cfb0b8c38d46798d8631ba173c2e705d630aa335c7610e8e00b2323d0cf21de121c85743758f361e5c128404f83fa014c0278374888b181422287750c8d192607c8ae28aeb192437e429f8aea3e82033c067053d195e35786830df5192613493f68c8f0b441c9433d867a0a7a321c65928c119062e492ac8ab3181422241ef83ca07bc8a0426f8ab209ba31ec2a50c3e1b5a137c77104dd18ee3138eee8c6f18ac31986a68c5f4934999462da47a188c876870d21ed188e384871321dd13ee27d82a28c4307949f79140864b0e8c90f41f58bca178c5d34065883e0fd48ec81f5064a))) (q (ReplayFast.packedGroup 6 0x16d466581891f3a068c7344247860e097c117823b048e14241db804f27d2042c2a384830b6a072666581891f023de47348fc1068219340e4450b836e0f0a284c79b060e0edc123804f27d2097c284850b06e2146c9b287670c0a0f3c0a081ad034e159c2e585f90d0d146e66581891f723f0424b8e688a170edc2da8ccb03123f2a284c039199606247dc8fc10e163f1a274cc8519e209741a34437802600449cc440380264e0a1e1cce10a6e33621bbc2ff0db9097e35d82df009e097c17a82ff0672001a1b8ccfd191a33dc2a78cd8867330946018be9182e2f5c20583eb07420f0a12fc04f0db907be0f78c02842f0e7c1d08ca2809f438c027417986e21d5c0bc837681d706dc65540b187422fa2027c0b1009e085c1dd83f926521d1407541db83b6068c0cc8e6a83b73a2c0cb8f9e829b1504a6740b1809e4bbc02792e9042e2f1c0a69479042e097c058804f266a45745ce80cd294a1fcc92385852512076c08481751dd603e45eb425f8c9e013a10bc04f0fe621220edcc7d01ee331a0a6c0c3009d023e12e82e3226203b458488570a424d82027c40318a210148ae93c10176338436384e919e6013c0478e3119ce179c907849a811f2e3c65f817519e6106c20293c1195619a467585af171e32ac8ae80bb19c21b1c3d283ed062602241ce933502b62e7467381710bce052426285270dd2126c45588af22e621d444088730a320dbc12f833903b6023a044c2e31615013e20293c10bfe10dc211804f0632418c96980790db60224332814c809f100c027843722ba03345ce93350a12020460183b7042d14260b89247063e525460144e9880a4f0431a84378806314420293c1086e3382271c08b005912761ce8cbe88e710bc8fb840f193511c607c86ed297a4c3492d4403836e10149e08006809f10142ff92f1009d0f761eb816d87ba0c740b642a187d60e6c13f94ee83e703b411441af8dd60b9483c4165880609941509145084e1eb49e781f302ca06ba15ec861057a220221bc0f719090f0e2f5880a871341d4216909a843f1a942a341ef85ca2f5a0a5c2ff03dd001e003814b043e17cc1c486010fee185c2d8854887130f2c1c4820907862aac1fb87f71ec611cc5bf43c387860e262db83cb041211c43d28481017612742f586c30a4e10dc1c48aac893b1fdc1fb8f6304122acc5c184738dd203c457844718796082424081c101762ad45dc8bad0a761e8c2f586c307110f2e3fa800b07960e8e3d483a2880f17c43fa8616843f001c2d9821e87532dac07c8694843f001c661821e871b1bac49b421f871a052c00387f7109216ec1428b370fee0ea436e88490d72087c46883e5167e0f6e2f58aa8843f1ae43e58107043d0ea63fb85bb10921f2c3a58b0f294a041c03c91c3299649cc37485370c8e120409c83a887930fc42f58690871b052c1c68006878707045d4438d8fee21240e08b408713154c28743678dc61a42159c25d05c20cba0a8d1251251052e0038151029508a626286e90a110546661815117122a9c29d82b304522e4a159ccc30be60e320a8ccc30712330c88a80bb02a20d9c0e8c3eb056505460dd8cc3222a02ec0a88ab50a4e13149d6893b115a1fc42b292e1155a1aec9a9415199861ce20a5c00702a2052c0e88b89071306ec55541d183a20e245a4438d8ad211d21c4c7b30ced07463d986dd05da0fac0dd8a9f03a20e34293934d123a0f6c55a41d18f661ae415581d106162ad41c3c7eb20e9052e0a887b30dba001c0a58b89169a1b141c38521269a2ea43f583530b662dfc0c4838917450e1e5a685f308ea2ea49a6852d0b762e52130c6eb0d21052e003815104c2052c5ae8b4925b624a4891917324162e4c9a085bb0dc616cc1c3828484c305442f585d51252448c00393ad0bd6175449888b10f661ae40a586dd04c216ec29391570b6e0a1422c8b4e84c317ac2ea893111620fac17482610a42151448e82850dc60f0c9a091570b6e1a6a1e1d1570b6e1d1a130c5f308ea2dac293905f05f22d020a5c14b03a317ac3d986b90dd607443498b4883a30faca5b414b8a9e2d240a58b9282a3001c13081d117122d345b08ba705d21eac0dd8aab080a457499a80bb02b61fc495385652a224b841158b73291e1ccc3a0873b0d76054495582030736108c5bf41d1800e07441e58366871b06ec55041d1800e07441c68b9116aa1ae41749342871b001c130838d16922d74363873e871b17c40e887a5071a10148ae80bb0fe215942d9916f169e2d4435d85e70aa6131429392ae871b4d240e8c26103a21b745dc8b690d721fac1a9936703122e0c5d8838982fa3f2a0e8c1d102462e4a1c3c11d171907460e88b570247101409141d18d8e0ba43d5840522ba4cd405d815b02462dac3f892a70aca54441158b79291e1ccc3a0873b02a24aac10184230b15048e0e8812284c30aac19f8261169a2e9c12e8123065e2ea21b3cb9103762aca130c0c104c10cfe17282e31691030620c86eb098a149c060432f8de61882130c26101ee2d5a130c2ab02462d540a5c5f308ea148437041238fd6180c09183cf11fa1f7c345877d25ae0e22091c5f10fd645bc3e280790efa4b5c111411d898a148c285406583123e52003cba5000e02c41fa811d1562048c29d8261176a1b0c0798b6705e6052c12187ed1fea2ddc0328bb7093a) (q (ReplayFast.packedGroup 6 0x195410c408f8dd6023a28ac4092a11144e3628d0c851714ac145450b883614a2284c2e3008112ce1f684b289d31fe4920445d82b60dfa1e0c1b9037a2ab219cc3c1286104660dc81bf02320ce40e18119037e06e422e833986722d245c484e585b62e4222ec119037206f419383f3077600ac67c92211566537454f82df08b9127619f860a823350fc08c449b85c611c208cc1bf03720c9c26b83391c6200ac5c982ef17160464194829f16f508a620a822888e7112c63344558cf2317a1ffc5150b2d03f63d68427279e0fec2ed83fb04ca0bd4071817b03e20a9430f80fd005105b620d8413170904663a2867b07fe108c18c83b106aa4b4c332811907620c643a283ff09c64faa07ec0fd02d90f0e88986f88783000c1aa43a98d86126a1b9c0990ac5092616b82d30d0607ea123c249048d0b66a6f93ea83d707aca08426d84da0b6219fc5390a6508c60a284f9027d07c617a826507f607c2015c33f045e08c426b81b906e6070c01583a925de07d496743a991c6448c93688e322e6070c1d4402ba5de07d40158ba88317062c0d34373837a070c0dc94dd09ae38c455985bf24da24ec4a09127117a00cc3058a9f0a72445c2c94231837218240968e31046207d40df8b891716154c1b943778b8e08021b9c1bf17221e8c29c851284631824096943f21c606fc11843718c56189c3bb436397520b6c5ab42b981e20ae2118cb8904622e4a19fc363067e08bc0dc81bd01ce0dc418083f325de438c06f81a727ea0eeca0384fb03ca2cea1b8c1b9037a039c5a892ef01ee2e8a1b1c33f06c64bbc177402b805649b21b1c33f045e10a432981b9037a2a7c3778ab486970974171845500650d060dc8ba2867f0cfc0df8328867f0bbc19cc12d0c11098636283f104c10cae07182a2865306e45c6429f90ca1d5c0be872e84eb0fc455d425f95c2529456d422f845e06e45ac422f84be06e413a82ef16c22d942f185390b4e070c5b584d716d24d8c3058b4311c61b04891822e84eb4bbc2d3425f837206fc5ae425585c61392124c29f0342066c79b42479cda3a340ca8e5a84632d2420c833f046108ee0198b4884631bac3638c56845f21945ad42278132051a10bc267099d05560f6918681130fb420b808881f7082c21183b70ed21dbc24f935d06c6503407a80fb01fa055435180290132095a108c17d0eae0dca100c41720e502c60fd82d4812702c49778092816302c410082ff18050806058820105f2300a100c0b105be321420b8c51009e33c465586c504ba04c6098815187de1e8ca46413190c604c2075c5e9155102c605880eb16ed02c60588151009e0e845da41518126445c16f83e7009e02c4206842f111a21840a88c9905f230920a8c04f18d60b7c098c0f909c902c616f813105fe0be40a883a116a60be416f840d07ce02c4044c25d0d8a1e8c0444151881a0f9c217888f01620544362825d04fd02c60db8b66811302c419482750111061e2fe856a82f703eca284151836e2d4a098c17b167902c63d18ad90656512c1414093809e024c058830105f60c0c5e38c2517d2305c5eb8c2701b30fb4a5b40b181260b7c02780b1195e32ac65c8231268502c6049804f000e0b7c06c82f505f24fa45e38c251806305c61380b107da04c206cc093009e1fe400382df06820bfc1bb93e91c6a061c1d08c5119c232146798cf101b20fb496d825d083205420c3c04f27d2061c62d8d0919c219f4648857508e609740e4c27f111d061e027800727d208441f785eb0f7624a449a9123102211cc642926d19e504c62f594f081b331442748ce08127024c18082fb06062f1c60b80f717ad024e0038093026e04ec027818705fe0be41bb93e901b2092411986a504021da41c98371253e0f0c1a540d9809e061c17f93e906ee001c04981370276036411d8227040210943b48509050a16d412a40d9809e061c17f93e906ee001c04981370276072410084250ed204c428482850b72068c0cf80d90daa3962098d3e902610726027818706ee0bfc9f48007012604dc09d810b045e0edc0e493e90b6a0a1428585af21da3a8c95984952159072628d81c8830f001c058809301760b7c027818705ea4fa46128bc718062fa460b858f28f5061e06f83068127001c0c38007048e013c10886c30126097c1e083390d4a092c14285370a8e0f0c8474201842e3a240ce81971e8e3e7493d820103110ce600382df009e0ce21e0c2490f121e64183872507810d2e744908f091a4222049c00701260bfc17a82df009e0d0610882470d860ce2123c1b719c108c63618cb682630d040988284816302c46014211836e33c2049c0070126061e17c817b836e300a049c24704be024c09a813d02f6013c9f48007050a04c407581a30742391c07c8c8482633a240ce81971e8e3e742da85b90695024e1238307009e4fa4003825f030e14240988093046202641088217084a1da405e838f07a20c7c01480b90b9a06b210bc217093a32aa108c48304223fbc23145098906013c9f4800706820f0e07581a307420f0c7514341a126423c24b8e888423424c84784912101061e1838285013a16d412f804f27d2001c183824706821da421285b904aa08440a08509030e008c9bd45098ed210941c883d1034e1b54009937a84ab09541c9838f12320c7c260807f80fe061a1a0c285013a) (ReplayFast.packedGroup 6 0x133e0158bb6896700ac5da449d80562b3a24dc02b189111fe0158c6a889f00ac62d444180563142214c02b18c510160158b3c87bb00ac5f443d580562f5a1e0c02b178d0e2e0158c2686c700ac60b435b80562ac21a6c02b16490d2e0158c90869300ac642433f805633ca19ec02b1a150cce0158d14865300ac59342f58056326a177c02b18d90b6e7a68f5b090e3d4a13cc265290e45120e9c11d160a06d45c8411d805633c4177811d005633c430a82db19b616dc13c411d80562e440bb82db19b633c423682f5119e234c407883b0402321c19481d319ea0474301833119c50ca601582db19b633c4374811d0b6e338c2a1827885eb00ac67885970aa616dc67441d58fa624f449f880d101e07542ca41d3805633c437186e903a633d2166c7730ded09e617a802b090633c46618c5304f217cc070852d180a0b348db850109860ca40a180ed0a1611d467a42cd80560384678812d1986314c60285f30a0a0ccc26182cd06530b7c17c8c87082e097436f42f5805633c46618c5319c6120c13c846319d2116429b86c70dba42b213cc02b19e209e42dd8cda84f30bd413c8b05090633b4008923f232614bc288427980560bd46768011002a004c67885f303960f547fc8ce9008e05045c880ed02ee11d467a9503106a203413c411f8a5a047a17ac02b0b6633c2177c5b319d90b6e01585bb19e10ade3d787b100590a7e3f5829f055b109c30c429f89fe4d02147c3cf1d8d09fe03a847e84f3154c227420785be137413c827b1d8907c632f8206835b17cc93a40f382fa20cc43a80f28083103436282e904ba010413f8862812f01ec04b40198bfa006401481f103590a2e94d8250839f00ac61e8c6b06b6318a0e3c4f7256507160158c02818700ac57680c3164906fe20481c6837b18342ee41b98056309208cc02b158103cea5e946906dd030e2cf8b18810f00ac5fa40838d8a1b0c626403380562ca40e08b24805706fc0158033056e03ca019c1b90c12020c88b80870e420462015c119037a06e415b802b0f660bbc01991170b26030c80e94b707de2a8a0dec6090106445c04381190bca06e45ae82611691021e04381b9172504660de828b0232071415b81b9156507161568119851e071414f80e70852193c07981c5023206e43688aa31542073c552429f838a193c0dc8aa5053e52941e0428f838a1822145c1bd010e0a3c14581c5051f021ca6e428b856e33d211dc4010ea108be99c8ab4818706e404381bd1569021e043822f025a020a043c1bf010e030c0dc8b6e810f06fc11d85af04761d9c302822f0106038406193c1038a445c1e782ad0fc61b8c0dc8083010e2d24145828f050a0b7c2a08525166508ee117808301860b6c1a482ad222e14c42f2860b11ca449c0dc823a85b708bc04180c3038a06a40ad82ad0372021c1c58b8c855b06e45c8422f818618220f8c3d3099d075e0a9817081870adc06180f38486536a061c0f3018603cc80d83bf045e075a079c1b9056e0bbc16d82b70852082401583f50cfe445c0f8859301e61b0c3d18aa307de51ec49489310fda241c7b182ad154900ce15b867f0bca06f454f8033069624cc05d88bd22ce1272177c1bd15410b6e3f6842107ee10fc22083bf06120ade97780828503161c2de422fa2220c22108c413093507e61e894fc83eb01ec09f41d58b8614620e2d3390105021e0df8b8a8107071404181b9010e1fb44248b36810f07140ea808307ee108417781b90fda21247b194b922f2062436e8b3f0a721b0c87e8fcb026a06c4795408383aa071417781b901060cfc5d98bb1050200ac5b2857116e9020e0ea81c503720fdc0fa82fb0e5a146c1218ff50f0a0eec19e86dd03f22de45b68087010507e60e28399037245d40dc863f166107d60dc81d503ea00ac0fc8b7316f213c411741f9837207540fa81c503f22d845d48ba707de09841088b4d0d822dfa0fcc1d5037207e415b836317710ade0dc81d508360adc1f794b703720b6c5a142b796d230b45aa41f983aa07140dc86c1297e037c15b92fb02b607e45dc838b175907e60dc81f509e107560e280c3038a4ba40e281b903aa07e43f994a51092438c17a8ba916fe0a7c5d042f5856e05b4015915d25c202ec35d82f516f212cc5ab42f5985a2caa15bcb6b16b60a7c5b141f9837207540b682ef16ca0cfc5d990e3185a2d420eac64f038b07140dc81bf17120ca417a8427056e2d2427281b9037e0ca417a81c5084e0adc08c9335080a0d340fc92d30fca08ac0ea434d837206fc17a81c501f62cca15bc26501be100407482b7034e0d345b742f5837206fc5c4832900562d745b782b701ee2d2215bd0e3056e2e420e2c1b9037e2e245c985e3038a0f745c886c305ea04645a48b6f07da2aa217ac329037252fc06982f487bb45740df81b91712438c5a486c70d0a2e4a17acb7b053e2e2a0e2c1b9037e071215bc0df080252fc0d38b8b02b60e2a108c6eb06263dbc10882b515e10ab64198417062652f444082ad056e1c6a0b2c7ad05ea109c06d93cf02ca1bec36983dd10250ca6177832886830f9c28a433f85de0d0207dc2f901f50a260018288811718ac045433d867a1b220f8c33f000d036e06d81f08a370fdc67c44d985ea1c02074c2f501d107d60fa8006842f08bc638402b864e00aa06bc0d7042d084e26c82128433))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8a05bc0c709a602dc09f4069802a0074052406780d2019a24ec17700b10426011801d0211116602787f50151113684890830922425207ec04f01f910ce3f8920b089a0472209c04f0ff207bc010867e87c3062433b8fc087b300dc3258495194d0f360c486771f1d015e02b8284875b198c8fe421387f610948de876904261caa05ec1e505fe0f5c1ec93c9280e02f21adc46d05090d3638b91bd07c21af41e6432984ee09ec80042f1876253fa144c3dd0809047e26e839b0a450466260811f050903f626b83a6818711641424027874e030c013831907fa10741d68e31094a03f42d381190652135c1a685e924da098449d849d224e445c144868b08660d52013c0c3004e0bc40e185e485e306dc1ad41198386030a013c32905e20d340618027077638c42d385e901fa0984936849d1276445c893868b0f6a1ccc08c81e529da505207ec0fd0185009e19482f1069a17941f58027222e15cc2f140278c7e1274013835a85e30bc41d340278bca0e7c20a802685e3135c061c0c3074d072636281c88187104c1fb85251fea3d8c327821b0fda0d3419483ef018649b4a5b95171276178c05d9169222e127436292e68187104c1fb8ff50c9e086c17880c2834b069410d44078fea4cbc203466b8d5e123c3bb46358c061fbc1984581a4e618cc3189193003600742c042db85b60a12245c17702ea2fca242d041207e40f423dc48505090b6e243819108f60b6a1eec1c507420f7223dc47b1eaa12147a7447b891611ea243c6e71f6e3e942438fac88f712447a544638b6e4c12068c2f901a109b626986b504d90ffe2d68462859f06dc30542218a5a0a120b2c6ad052103263f680c881fb18d410d922081b7154c905871f127624f423d880d07fd008606d87ad084e4f3c37d816501fa008437a86d681c70fac1f88440817b119c07191408163109c07a80b0810b0ff418c84251d821dd42ac80bd07221a3c16786b700fa0884335808506a91c961a8853288571fdc3964227813210aa068c17b1902034411380288dcf1b9c248848b1f450ade0cb8e5884070adc101471b8e3614aa390d0690e0e41aa38bc3b50e2d1c7e573920a8e371b1427f471785f6108c97b470f8e1e2f2460c470f8d8a1b0c5e042cf859e02f234ac6dd0caa423a31ec19d032e3cda2fdce5b032239b22eaceb90e0a3aea2bac63d0bf61c1c385910488bf0e7c1d085d488171444299858d0942170a10bc60b042e15d20afc15f0d290726205825d0392117a0d7c7f90056041c0d74571869214c419f85710a210c060db834885ff330c04983fb05fe0c049e080070e0306dc0e246f789564832379cb9116de1cdc5c544378b6e16ec8fe843726091bbe04692828dcf3edc7d784851f4d14de29b82848dcb06dc00346e1914636cc081463da216441c38890fe8b9b1ba43768c8889a3173493440b984ce033c05c84d10c791b7e9398efb0d1a088a36dc12d000d03561fb80d48da31b4422082e50c411b563ab81d48da7182c17186468b531abc39842ef87e616a20d7d0790da2188417781af08811b4617182e906911b2697e85c28d7341d4a27906c849308e4124462385c60f0228ac6550dba151c29690fc89fb00ac08381ef20f1111e2a1847487c71b141f8840905d20e7c40543b388fe013c24e40b5816a0f8a179c7ed093108ce27f84470a29086e10d804d076608cc24c82f307f31fb41c542f383720bcc99383c08767039c119c04d0466086a12fc66106a908fe0da800684670bec08c421b87aa013617b82fd0606013410d863509321fb417a8621264e182210dc04d06060bdc31a80e78fe61262026c04d06060bdc0738ae1036a2da20bcc00b254e1d0ca4740e785ee0c0c3fa83f9009a0ecc89480e7036a2dac2d986e905722d6c5788b6481cf16cc953912915c62b5412f8ad301ce05e455040eb8b66039a026c2f706060bf402681c11862086c08281070dd21fdc796404d8fee1b143d9830305fa0bdc2db81050902070408380eb1e563cb436e84f909fa13547908f150e163c94125823f0466392c7828f09024e0132075c3f10d8a188c99380eb15b51abe31394428d373edc84681951eb5144e7b2932d21350f0e8c683c288ab1154363851288270d6c31f817508261a6c1949159128220e410086350486046234dc7ed0a4a18fc1ce81750ca606247d083bf02311a561ce8313206d08a61c583630452021a10bc6090bb6128410b4693808e011497d468b869a1b0c2f1468781f2182a342c3fd075519fe0e282e9078102160f680848afb15f4316870f0e2e440233ec3d1284119ee1f5880a8cf31b14220402b805651e20f7c02b03dd024e0158092809f00ac02740078056001a33bc02b1995199601594988cab00ac9f446498056503a323c02b16a518fe0158af88c6b00ac56f4621805630ba305c02b16cd18260158c988be300ac68445e580562c0a2f1c02b1621176e0158c7c8bab00ac65145c78056331a2e1c02b197d16fe0158cce8b6300ac66845a780562c622c9c02b1a05163e0158baa8b1b00ac6734575805632522b3c02b1a21158e0158d128a9700ac675453b80562e3a29cc02b149514ce0158cf08a6300ac670452b805630f2294c02b195d14960158aec8a4700ac5bb4515805632d2288c02b195513fe0158cb689e300ac65c44e580562eba26ec02b1701) (ReplayFast.packedGroup 6 0x3dc10d409385fe120c0278655089217a41f887bb1262216c04980bd06320b7c0ec821b0692108c1fe92d3076203fc19c41d985fe120c027865508be112205ec2df05fe024c224848308fe0ecc11986e5009e1b7432a825d082e042c15085310f4617a413083f10f760d1c19f8929125e076444088c506220ff400383e3073202f41aa803902b61ccc89e854a87c7170c0ba8039092d08ce1d9847f0892013c11982f90c120d242ed85e907c6182a119c47f0466071224bc1891f3a1e6c7e5423388fe0bfc241804f089206e42b0804f0c9208ca1d9c2ff0766188417c83c0876711fc17f810b07661104241854f089d124e0dc85e704c20e2a248c85510b6448c498926d25b60cca23fc2ff06060f0410d844905fe013c241865508fe117e2f483f108bd11fe10d847f01ee17c2246c44106060f0222fc45f0f75121e936838a890704b4049445f92522184284444988be1124718809288bf024c0e1821b01260bfc7188429809e159c214856307e252dc97785928893163c0db858c81b705dc06d4123a1c615fc0914445a7264dcc858406785fe019a209c48322f9102624191f0850b124c14243a989220a121d3c48d05090e8624b8284869b1fb41a642f186320bc21cfc63d0bf50dd69e083a686e7438c36b432b8bd60ea2166c0390dbd062e1fe818a857b0bfc195423b81be08ea045c63901150a5617f82948543047458240fda54e03f2137c40905410226171808884d70e841cf8bdc839f1d6459941bf8322067c7cd41618be63fe40239134826315bc8948208807316cc01c816081a714442988527098a51ec8c585188073073c098861b0dea00e432980d30b5e06fa119c0e3081a09ac49a88110cfe10ba0dfc04f030606fc0c386d6837f06dc08f85230c8e163c0df84dc823f117c08f4183881614ea069c13126ce1e6c09880fb0c361bd430282cd084e4d9c01c80930ece060c11981830302072c069804f01261e5c2da878f04de00b415e83d1071e0b4409f81432a4e0b3e7bb8546857b4f04a5981a70dba4b443364233884e0e4422283d1063e072c09f81432702069a0e7c04f0ca60b242994131839e194c098804f046614ca0e7c131039e08ce0db81eda22e001a0e7c1310072194c28881cf0ab21b8c2d7858d0b3e24a48b98401069203e426d93c10a61073e329853b009e00e432985af081504c632981cf0692110412e84170072144402785330da21b1409841cf81ea0b3c01c840d05c209741b981ed06be1b14150852308be073a0f6c1ed036e13720f6c1ed081a00e402782cf06e61e8c12e82e10ece10942ac83b704661b1415e88551252129c48091f5007606dc0c742bd8dc6499c15e4373809e0b260db84b2839302240e44233859e073e206865301c610bc4479127009e00e40e7852b0b5e08ca0e7c04f007207242d781ce83db194c24a4085a61a080201cc1ed010a00e2135d3d30caa11242c940398b66194c01c83bd038907b62d981618ca60e9a01cc5b30ca600e41d3414b85ca0c0201cc039010b0ff404240f5836e191a01cc5b3007203f43b086530a66052c9b385b50c36008414285af0dc603d422080e30a5a16340b086c50bd2104c895414b8b66194c1a48039082e0ff43428531038a052c36880bc8297037c0a540bd81fa14cc3d1844101c64b6c12e8929068e500444040398b6a00e2042d3c10dc900e62d98653074e00e43cb80bd0c3607b416882c90ca616cc94d86050ece021424a8373041a46142d585d70ab600a40e5826a83db02f42d980210c361d8407a865300720d3c243849503da0dd224ac7010809121e17c80fd0c9204b4142852d0a8e1a52226c3010c1502f62d98653017a10d609683a6861b210c08c40bd8b66194c1d380070b6600e42a382850c0a194c3b38591017a16bc461808502ce05ac3c7830d0232508c21a430d8a8e0a1429680fd25360c3422682ff23aa07bc811444d8dba195485690ed092a3a8a21ac52d0d2e0664243430d88fa01d431d868d014a1f8c26b823d29d902f63cb8039a6ca0f3c01c85b30a8e4f042a64039a6ca0f3c1eb936700721ff414285b30ca61d9c186879f27ca4ad424c844d004e192414280fd017a10d48ad85150da2545435c430d850a03f43c9868329be126435380270f4e4f0428a4307860e0bfc1864127824e3c6c0898ea0824f049c722421d843a15bc98f820888e31264013446d8b6e18443069006882b150429f8026859716cc06a8188809b013431280ee809b03bc3ab87f706be06240ba81c1009a0b2c20f8887036a10543348ac515de1b147e6866b1f9510561fb87f7087e17cc99542cb836a0134077866915a501363fb83bb17f64be4026841f036a2ada05ac5b30ae602d420a8481000e038407787570b760a1429686e908da07520b6c52f050902d605a81c10902001c0708535156902d62b9835f038205b4003911716ae12040708ab50be60fdc436857d0f562c3c3fa800b265e4af41a180ef03120bac078817d08e23e2c7748b6b059602d22bec007222e07045ab8bb916821b1424083f10486001c0708ab505d602ec98a8b6a8ae707042b980d5170915ce2b986e90902001c07083f70fee3d8c552841b01e214d417592571f7a1d6c5c14573800e445c06a8b4688ef11dc1424525828a009a26bc57d0c5a1c84316870b0e2241ba260c6e90dda)) (q (ReplayFast.packedGroup 6 0x25043fd887710720dbc15a9502821b0aac10d810c8393423483e93732109047e08f809b0a75070e9b9905882fb0c6c35f41698c7209f4a04415da0a6416c9c68e7e82633aac9c690d48237167c5a24113816a039e07381ed000e040425986470d8a0fc4990808882034bbc01340ff800e120c10d8321004d039e02780e7004d03ce2f7861709a2472c8b8805501fd0346132842302ba1b32044c041011202ce0e080070b760b3430187eb06a600e42db83310262062405791eb06b63ed2057c1bb16f62e2c078817c811301040448647016602bc04982a7009e12cc305853b05c21b6c0e485228167001c05780b30a7604b4323800705d2040425986c50126109c01c84e50a46034426e80fb080903462068313073609bc1a0825b01e62232059c0af0fda212420240af804e0bcc01381bb0a7502260208007080a51ac2008374808301040f68b5680832d040598bb9015e2e4c2068007099e1b141748041175a17a433d81bb07322ad436d93c103522de42c2858b07a202245b585b3249e4942020c0af172602cc5dc84cf000e06ec55a854301c21b6c7bb8b7902d201040688b6a816702bc5c98007037608ba057c0b5099d02961e792f28137047c2e1839d0a21025e1768aa705d62d22036c463023101ae18e873d05b1018e0e78beb073a2f7a030d14f26090036059800c8053095c12c89390619003627684d280033be47ef80a5000212ec73784af1fb2128c7ed8061005219d400683d8805300dc3258a69000e205c26a8210801b029400084bb1cde046c089819d032e3b0c0e18ef0800302942dd80a51df200047ed84ab1cde077401482191fb202940008fdb095639bc01b8ef91fbe192c002806311ee45b477e91e708263b0c26a80a5095639bc0358f6d001a3ce43ca856d1fc901ae0cb800680c700a40008fdb1df23f7c00280631fce168c04b8f3a80c73be47ef82191fb2192c0528673282500a605280011fb612ac73780051de2045c2924001800a08647ec8ef91fbe00042c18ec28003094400282191fb23be4235811900c608540378ef91fbe19d4052809d0136095447b88f522da1bfc77e8ec3015e00a4000850d1fc6520c19a82ab040a3f3a000cefd1d860004035806d23ce3db47e784d5001a08d40038f39033e3f5a12acef92a563f7a128c5b5014908660528ef9096a39bc10c81dd9fae09640d18404814b3be47ef80a51cde35c47ed8283014a3be412882531fbe39bc1d08005271e3f640ee84f71d86065c202854302362a720eecef91fbe0294737938f1fb2001c96881dc84a33be47ef80a51cde35c414540a5814a3f5c10cc79b1fd1029677c8fdf073208640528004843309841cc8ef91fbe08647ec93731fb60a4494d82508433095413083991df2012c25884f71fc20a8c1408f6d0332191c12880730142013c10c425184a21012140c4f309d613dc15d85a105023dda12acef91fbe001c1488fdb26e63f64968825485230664141c3791ed909861cc8ef91fbe09840028283000e06640cf8f6d1e724b44a938fd904a24dcc145d29b1fb50a0e7ef8543014e0944039929b01423f6c02593731fb1098677c8fdf014b0ea49c98fd91fb6012c03a828b014909560cf8f3884331b142594211a2da10220eec1931e710766008930483873ce40068f6c82a348341a28144826b16ec110403b84ba1bac3e8893b224e45a420c87a507e209840a884a712021fec3db85e900761c8c10c4085810a142208acea521de35c486740bd822a024c2dd87f705f60bfc05e85430c6a0cc42d984d1020e16dc09a813701ba070c32093050cba15d20e1c6af0b5246dc18841358bde150c8b885050cc610da05ec11503b20c0c17d82ff017a095408381c3026a08420e1c0bd05f6041c08a82ff0dba024c3fb81c30f3a15d20e1c09303b202f412a82fb020e001c2d986eb01aa06241fb8479026e076a05ec09323a61b8c1818353038600e40ee81150b76076417f82df0e1e02f212ac11505fe1b7404985bb03b20bec22a8255020e088487b813508b5095637681d883bb024c2d981dc84231bac36e870f08b507760ec80f9012616ec1108411022a0c0c17f81dd042205f42db8bc283bb076407c830305fe024c6108bc507e21b1449380f7184618d460a411585fe0c0c0ec80930b7644a42d980fd161e1aec2db864f06720b7c08a81dd0dda088407c817d04aa14742e288191789095607c8411117e21a412a8bc482fb154c0be835b0a7a52f20eec1dd1882189461d41dd84222f9a08ac6ed017b04546508c3301f208841ad80bd0a1104561108bbd01f2105c12e83ed0a12208443188670b8a13242659169022a1fec45992e705060c5c18a851f00762fcc0ee829086730bfc1818093225207645f883470672189465943479a1e08446324339978619bc60e41d983b2024c2dd830305f60bfc97783f708f221b42d9813702764b4419c8b0f17b10ce603c91c3062349cc08c41d983b208ce2d9809283b30c0c17d8bd5012602d4049830305f6076411985b717a508ce17d809306a2036c0e08c7283b3024c3fb830305f60bfc1f9869d0776070c0ec843f07ae08cc3a48bd317b616645e542338f3e0dc49f541d981260fcc17f87f7077610fc1eb879305b103fe2db85bb236d02f643388b30a3d024e04984830dc9024e17f848d0906013c04985f1023a) (q (ReplayFast.packedGroup 6 0x430a056c07f03d20cb409c813302164dcc78c90591da64004194803d015a3fac4208823018907ce0f986152209081e19681330976081c98d93731e3206c47d842079e2606c47d4420580fe051a0f9c1f300fe41a480a8207080a001c12982bd0da6191c1078277040a13dc76c4207a20a3ab40d1879b2125081675690b7271a435c4958847263507ce80a807f20d204cc09c8ed9054609dc32381b72636110403892fb07ee549c91b918483a34314873938d1d75020e0dd808303a504263848108813f027c75241098212412a098c131216906f681c8f2b1dbe407c157842d03be430a0b5d029211242047f890431e22081c9d2415f9d7a431c9c690e882b702348044123a44e465428340f781ee42b204fc09f215d046e0159078821339e49c6905481ef090486640f38c2a02f206ccfb9032e3a8a05ec103055a4bfa059c0930e2a1c1c82882851cf9024e049847b074e3a42049d0a1050a3a6a005c07f0be615ac04980b300b6459405d800b01b22fec05e40d998d23164633920f0655002e03f800b0f2a116205ec0d900b602cc079883f017903ce215805a81b3016c05980931a0e03dc2158c96818f0fc4a5b40bd982a2f9c61080d917a9016e059805b012617cc2b58c4f19de337c36380bd22ba1ba406340bd8126016c677841b0166337c0f9809300b633bc0598cdf0be615ac62786c700fe1ba429380c7266a02f40a282a901e61fc494440f39e3e06c47dd40bd8126016c2f9856b189e02cc66f86c719de1ba40639335017a0422063ccef0792047205ec05b0be615ac627807f0166337c07b8c831802024c36e8079231a031c3d582d7041a072c0a981bc8167016c97780e100fe03cc2a1814301da17cc2b58c4f26720474362812d19524f041f2809319de106c2198927040a339202dc5f30ad602cc29085450a8602f402d8c5905d24d341488d050d7604263f892e080b702f405985430a4217cc2b5805b021209bc93e410985d2319c23983eb07b5016e0598545001e4cd43f8951104564b8439d805b08d902f60db8088816716dc2f9856b01664ce42dd80bd036e02245a88221269902f60db8bb0816716ec2f9856b00fe10c405980bd18b20ba4084822120cd04262f9856b18b20ba40498d070fe234142258290817b14dc06190b520961fc417486dd08e642b2059cc611a020ba4363853720ce417c3f886dc812707040918093023a1b942f98446812717cc22381c10dca337c2f580930be615ac22581c101660fbc2db835319ca057c65e40938be615ac22581230dba070403f8093195230ec1748386812707042f9856b201e02ec0498c4f03a23162049c6db0382024c0db8cde812717cc23a900f019a02ec71884890be649d40b5856b08961e8c0e086030f5a01fc29082c703a203dc2878c830aa2109c13685dc80ff056c05e82b500fe095408e407f80fe08cc05e82b519ca046c049825919de04241a98ca9094232f212cc07f046602f415a8ce50bd20bfc13a8c4e84ab08cc07e82aa835b395c9c98e52827b06b409e828507523a1a0d6d07d1d0a4e3c846419da2ba1b7209ece81074241fa09dd38d21bd04de7db82851f4d027e9c68285219d01fe08d809f01fa04f412c8137012616ec17f809f01fa04f436e811b02ee16440d6900f0cce059c09d8221215a3a8c7dc938d00fe433209bc093013e04dc80741418b7649ca09ec12d013d042604985f3201e04ec23a409f8566046c04980bd056e06dc0bb85910be6042404f82550a8603cc0d495250f2e11d40ac85cd020e3f0c3888fba8213024c2f980bd060e0bfc36e86af0a8603840d4847528ee1734084809d049611f41548fc31f664e4c7dd41098126050408484030d55027e04980bd05660c1c08d81770b22056c09e86030fd60d4c2dd83310dc2062404f84311f6239a49c68fa8827b056c04980bd05660c1c08d81b702ee16442dd809f0b9a041c7e38eb50312023492381a3033a0edc7a3409f812604dc09e824b1ff20aa47dc8fc107524e4c7d4809f1f610ace08d8093036e16dc17c80bd17be0be408580bd02360adc1598bff06a2046a15bc59105550ad60db811a856706dc15042ab81261fc42b2933922ba544499a822b058a04ec09b858523021e4c08c4291844249f20adc5b70125046e08d80bd012616cc5c685b71716154c00386db03524ce45b7815b06fe047208dc29102360be4044840d05561f3c4a1881105be24f440682b307d210bc1cc80930b6e16cc00386db278206a4079875907a20f3c2c2878329e90ace04985bb0b6e16cc17f8b51169e154c1ad859485570bfc15582f91656024c15580890b6e16cc17c874f000e1b6c9e081a901e60f441e785850f36493c1c88759057d0aae148811b800e024c2d985b702362da45b18b650aa61b6c0d4845d16b1046e04985b701120a4417f82ab16aa2d3c936893b0db6449c08d42ab85660222079c543035203840794291a672001a145c28b08f60e9c74b428b9d3e0a14854428387524e3c7534281a1da0a14756427d87524e3c75141158e221c1408a426f8d8e11ca130ceb921ca4e34861425b86b6439212cc1b704ab02f417f825181060472117c22f033a0644734422f856e3cca10dd38d1d1908662c680c30a61085632a86dd0da241d2027c04f004d084636e865520e908162dc822083bb1e94208893b127a) (ReplayFast.packedGroup 6 0x98c0a6408f806e1aec34c81a5004e01fc07f9397028e148424a808f113e1bc41ea8421090e0e341c540ff806e19640d2802700fe013c07f86dd0d5e0e5435340ff834a013c013812904d20a52047c1a5004e01fc05480370d76023a01bc1a5004e01fc01b824f01ba057c05480ff011f0f041fc81a5009e06e401383f1011e05be28d83d482bf00dc0d2802700fe093c06e81c50f2e05160d2802700fe0e2206ec1a5009e06e401386c30d8a0d8c15e83c0806f00dc88b81a5004e00dc09680370cbe0694013807f03ee24640fe810b0022089c06e841523360694013807f009e046c3cb879304c2059c0af85f50e36036c2c687370541046e0d2802700fe3dea01bc1a5004e01fc7bd87970d32046c0d2804f0caa009c03f81e9207241d475c83890cfe068c150853108821a9496d846f0a6e24c48618907006e2b5c38c411b82361a9423781a5004e01fc352869f043e0514495814d8f2e03aa08dc49501ff0694013807f01be3fca07cd4bf013903de1ac82a9067503d63b1947e81df01fc928850328cd02760d2804f0a7603bc2a5405f834a013c3fc802700fe13f2020c04100be14ec0f9833f0b8619940e181a5004e01fc02787f901fe088438f893b127a03b407c912710ee113404e811f0a220c4ca3d836f0a6207fc0528374813b0694013812d1c62199c2a382192169010602f833f0dd2017c29d81f3067e01040e187d11276250445688390402540c22680ed013a19240d2802700fe013c3fc867f0802037c88b817904f2427204ec1a5004e01fc04e814d027e14c405d832a80bf070c1f58041034a009c17282e900be113407f893b224e03d411d86bb02dd010633281c3034a009c03f804f008214843fc811b00be03fc37489431f7a204435d86c30d8a08ec22780e301ee1102020c041092a070c0d2802700fe017c0c19047023e03fc4a08943107220440d981dd01ee1b920eec1a5004e01fc29d81f31f2a08040cf844d1902461479f41b3834a009c1e280e303ca0cbc074844c8307069402787f881ef19940d28027085e04b408f405f867e06dc2674041873219940e1805f0a7601041f5842f223203fa02fc495077a07c41cc8665034a009c03f804f036e170c19f8511030607cc07b831301fe25040ee8839089a06cc07680a51902017a0f9c1750b8507c60d28495046a08dc02787f9034a009c03f9067034a009c03f906d00ca39fc2da83a080cb0694013807f0cee01920f4c1a5009e1b7432a909a83870694027802705920472025c07f0096070a0d2c499036a48b40d281b501e2001c0f484cf24ae445c32341e985e648b20d2c7f3096503fe9d686c8816b1e7473681991d1901b603681b5016901b60d282fd00da06d407f41a5834a445c11f41e1a5f6545c923410b849e095c029934a81ff12cc07f864680db03f408581e903c21fcc238915d03e24b8427c864f03e6107c18493350bfe0fdc3e283430b12101c30085d10d962e7433085850b7600fc8c9931100d907ce2ff83f70f8a1e5497c41f18fe6042c1e5847083d31fcc19241e18fe617fc1fb83a30f89046e083811a83bf1fe433f8210839b453c26b41a580fe0692098c6f909ad03ae1458130806703ac57486e500662bfa075c007004e03ac58a86e503822bfa075c0eb036e2bfa075c02701d6009c33480d515e5070e0288146837b068c0cf81991d3e3d641d28fb4831b416c9b9905282f3037c20080e909b210e40d3416f8f76177c2b54167a116086c841413b80fe02a2077c58d0e4a144206dc42d02b9013685e813b1d6500ce01380070382013458a802710da05bc0e08b1d02ce0fcc2d987f702f20eec0778033087e154c0bb841f06ee2b8a026c027000e013406a802710da05bc0b38af50b6605e407780db15f5013601380070b6601320b5d3ad0dd21c7207bc3e707de14ca031c26b00c5024e04980f6818b2f040618bc2817b39d473b93731cf5017e2fc922f0ea50126125823905a9006600c804900fe04e425e868303e20a8c19681330f3a02f411c805f018a1e5c33f9074817b01fc085816a8093012400c84bd0a8602b412680070f2e1a0c2d9818d037a1be48a886b5017906f605686830d46063414f82c10dfa1ad401c80bd88da144a056c6830d4e20dc89b87870179012600c804900fe04e425e868303e20cb4099810b015a09340b5c16b0f2e06f483a414f8f2e41d2062c4bd00fe1c5c1a6862e815b006434184bd0d4e453c01c86ee809304e425e86830472017ca9386a7229e0d4c16740198976081c1968133015a00640248f2326e63c62024c07f065a03140a780710272012467d81c31db2435c092901483874dcc8ce8ed3039a4002062c1c320d1012609980c5065a053c038813902160abc0f08ed9212610b40cf81df1ebe40540239325249e01242d9854683c30abc09980c500e20cb409c810b26e63b4c844842d033e077c7ab900121ca011c99286150092151a0a7d03326e640ba024c07f0a86012497f8107029e3fcc21086a103f9053e88b86d0809301fc02440c580fe001c2a186870093029467c8374803301c409c813300fe413c7898ecf205a42dc157919d109646847f58ffb009233ec840842d218618542a380190c164bd429d4019833e3d440a78018815b04e4099807f021607a40f980ad209e3c4c7678ffb0c9a09dc0f084d51dba)))) (q (q (ReplayFast.packedGroup 6 0x10e0018071031500f60d2802701be000200dc1a5004e01fc00d403b806e00041fd81a5004e01fc02782a30cfa097c27d4037802610d2010c039003e00040d280270426019200dc4210191004e0d2810080070694013800325de10d4001c00104ce0fec0d2802700fe033c30f82a52282008c00d801f006a013c233800303de017c7608301030a00e433b86ed1f21000e0d2802700fe00041fd83bb0876006c011800107f60694013801300ce000c13383df00fe033c8a0802101da1084114402180020694013807f009e035c05c401f821a0084000c03b006e069402780270002047412181b880030694013800100fe00ec20f92f70f361cb2000c0430092007c01c80370086012400f8531038a11042f584c50a4e038c58689311162139c05f80bb22ae00f43d18933110624a40d2804f0dba14e42a5935f0aae15542c693d700d609cc000864b0e1a05940694001808600ec00081a5004e03ec1f0406b808600ec0d2802700fe03ec1e64049806e071401a837507a6069401381a9025a00ec0bd80e3006e010c03f804f22c2020404e840b0b1a00e426f85e906ce0cfa021c037034a013c013865525de19e4150401f834a013c36e80370002009c03f82a10a621fe419f80e30bd641d400f91048077010c01b803500760d240bc80390a9605dc042403b80860694013807f25de00ec02482a705e901261a581a5009e1c0c304403b834a009c03f804f25de1b7432a804305c641d43f680490be200ec19e4049834a009c03f804f25de195436e804305c641d43f683f71fea01242df80c70b6101260d2802700fe013c97786550dba010c17190750fda0fdc7fa8035000212440ba8f8f24f601ac71883bb009210a43138155092501ae171825d034a013c0f080bb050e24041f684fe80930694013807f009e4bbc32a86dd20ea1fb41fb8ff5079a38c42148469209e16d40614043806e00d40d2802700fe110431092ef07ee113c7fa849b02ea4c6201bc1b7006b0694013807f009e039c29d8035006e191c17480890f9613a201bc037000d00d60038035006f06940c38026806b069402784b301ce14ec32382e90d8a02243e581a5004e01fc02787f9229e456c83a401f8e1a1a42000c03500860104000811f007219dc0c4815e800300dc02180870082000400f822d046e0694027802707fa04b40be86550dba010c01c86770235010e00f8001041600d401b86d10002007c11c81a5004e01fc0278797011e085201bc01f000208b402440358f2e007c0d28849004d007e0d2802700fe007c01a841d076a4bda01ac01f0002069401386511051007e021803705121e740008689034a009c03f804f0f0e1e5c823867f0802037c01a818704f2007c3ee4035806e06940138043051201fc3ce90470cfe03a41388035080209946fb800100820e141238404808700dc144879d034a009c03f81ef008500de0008689006e20a49fe836500bd00de0d2804f004219fc01b878d0ff200e4094879d06320ff416c4037804219fc3ce80010d120694013807f208e0ff4324806b0632108ca6f82028043069401380cb00420102000c001006e026401a8087834a009c03f83bb1ef500060008037013200d404380b1069e032c02f40b1810e00040d2802700fe0104324802103de00e406e409980920002043c001006e0914024c1a5004e01fc027840101be445c2544001834a009c0008797109200dc000824d034a009c0588087013201fc027804901de06ba024c037000209340d280270162021c04c807f009206043b681790df6127a024c0b10f2e00dc0d2802700fe013c15491bb063e01241e7842307560852024c037000209340d280270162021c3cb869f0d46089403f804f071e03d43bd80f702f209240fd812b009206a498094b10caa051404e40878ed2109401c8087072502c63cb8037034a009c000869f049a1a8c03f80ff00821f2c01c808900ca19dc0c486d11f42109c05891c9013503fe3cb81a5004e21240004087871e0c7c8dd400180020694013807f009e4bbc1fb86550dba3fd407f83990152146c3c08009029e40941b48086829f188c1ea40ff834a013c000802725de1b7432a814f0c4605bc3cc872d01fd05be0d2816f004d053e0d2802700fe41d43cc904280030694013807f0cfe000402080390c920376032867703121e647c240438f2e411a000c0370002053c112867f01ba010a0a7c5fd034a009c070804f0cb21abc36c86a70d6212f425b850080870694013807f029d00061af8037044a0694013807f0cfe000402786550dba077c9359075069e413c3cc878d0086410c83883dd031d05e60d2802700fe013c0d7415f8f3a1e5c7d041298f2e019208dc7971f9503fe1df83d4811f0694013807f01c206a40a3813f109a1504964815c806f1e7407f811b034a009c03f808f049e00dc32c86a50d3e04a414e828d0536079c0a3813f0df6151c36785c109c60c8c213804082530694013807f009e4b1ca24848f0d6602c426f804081ff046c0d2802700fe023c1278037009e03fc3528129053a06ba094c657034a013c3fc802700fe051c09f884d273a07440b380db06921bac19f40ff834a009c03f808f049e00dc07f829d028e1a9488b854681ff046c0d2802700fe023c01b804f0dba1b4411886a500720d8407f814709ea1e5c0ae40ff89f2) (q (ReplayFast.packedGroup 6 0x2f40428066817b01fc0428083a2161c3483a405980ce441202bc07f00ae453c042805900ce189c04c8083220e4414158801f010f02cc86f81330a2e3c92041c07f00ae453c042805900ce189c04c80830e1a41d4158801f0319020e03f8057229e021402c80670c4e026488582b1003e01de862937321cd019e03387050e2641e2033d1070e1241b202cc085001a01fc32c865b0c861a8c08f80590cb2021404c86a300fe0034321865f0cba025480f90c31dbe41d413b80c480b30254387405780ae021c006809b0fc20f3c06540578f5a18a4315809501e61e2c1ae805700b2008c26940598c561eb40068039020202fa02bc0470072003404a807f027e04442e981008043003404c8020803f003404c801e801b02dc040809900b200343188057007249ca02bc059001a18c4314809500fe04e40338121013201dc02b8059013204e4090808500fe0254033800d0c5218c403b804d010502ce05990df21524e3c74f408380fe04e404a805900ce021409080bc80ef0214090813901321a9c3c980fb0f82011c041826080b3042403b81210272026404280390f3a1e1ca828047028e18ac31986390aba03bc35386f9025e074403f80a9024204e404c85cd00b2036c1ad908a825f04bc03f82d7041a072a03bc039010a011c0a2810900ee050c3e0814d0296020e04a80c70105053603f80a903120dec8bc41438bb2050a0a5c139010a0514090814b017b02641304077829602140238145024204e404c826100fe026409c812100ee0136389804c80ef02f403b81971f19052e084809924e6464c319801d0006157a077c0e101de0b02059c0b326e635c474b4147800600e42ec8101121e04420a2c0c70132025400981090dba4cd4338921f02a61ca401c855e828715ec1c14121812a026409092b30c5202740068141816e15e4084c03b0bb902ce759938d2179027e7d5847b1f7d016e11090d506b6016a049c0b3013e024c0598108826b055c8dd40e59eb6067c84640cd81ca03341d4847b21b5033685293932171008e01180cd020504c6825904d27264122061c0c31eb504b67328e610752399a095ceaf05063a4a094d05526e6412a072d0f1088a4342047c0c70339004e096808f0dba18ec09580130262181c00180390f361e5c00380a704fe039498880a1238204a2072c01d01ca040a098c12b0026023c31d808500061e6c3cb80072996046409e950103460664732412d8a9204ae04780c70db904a634d81bf01873d4c9b98f4c8107020c25f81b704a102b62168bff01862ff2000c0ad000103ce0798000823f3564000405b80b60002005c00b00010476807800082370504000410d85960002081c16100010406236800081ff45c400040fb907e000207cc3ff0001035606a800081ef134400040f5853e0002077c2ad000103b6218800081d3070400040e784460002071c47500010386081800081bf186400040dd86a6000206bc4430001034e1cb800081a321b400040cfaa220002065c479000103262408000818f330c00040c1a01a000205fcff9000102ee30080008173183c00040b78c1a0002058c5ad000102762f680008137180c00040998a8a000204ac5430001023e3f88000810f1fac00040858c2a0002040c611000101f62f9800080f317bc00040778d3202f46b8938f209101ae03c90e30c75019e35880b680cb1ba404440478002001c0d4854300fe03840a385ef008e14042618001000e150c03f80e1028603b4032850b0111011e0008047096a4b242c391fd236e189c31484750261019609a800080c700042f786830d52444c37e405f800217bc34183c280a71fdc000404f809e014c75483a91d61014e9c7828521e5013e85d8e95074242ca024d3931ae23aa2021c1b5098101062dd8000807700ec000403d8bba0e040eb403b8b76003a01cc5b3000100de0a68118806b3f24000403382ee15ba015c5690001009e7d28fad26e63eda00dc063039d004e0b685370065000e2db8001834a009c0008003006e0fd4009841f0e2e037c977802b25f5004e0d2804f000600dc0098001004e1b04a5f82168027006c0d2804f006a0ccc00980c10be100d601a8013802600da01ac0370036000401a81a5004e1b04a5f803907de00eca5b85b10942158a01dc0350b8e12842c940398036000c29480c109e100de01a81b7006e000488b801b0386000c2b84037800210040d2802701be069c2b585cf297e006c02080e900a60342015c16906e5006e0018001006a0694013801b0bee00e4a5f81b701390086346801f8092464200dc001034a009c03f87270036109c0008003034a009c20080df030e0dcc0b481a6803700d401c801b02960694001800101f2009a00dc0350006026c0c48677034a009c03f80650f363e12001c1a5004e01fc00f801b004200ac0f7803b0006192401b80390cee3e12001c03b00060d9403e834e8077006c00f802b00bd000e0d280270002037c001818a806f006c0208039031100ae0108001034a009c0f280df007500861de879b0762006c00f81ef0042010200dc3bb034a009c03f804f00360bbc1eb8043006e000c00f8001006a02a4a03803d051e119c1d7818b0ad6172c2e480490c2616f404a802b03b5012603f807503e9010e1dd8001034a009c03f82ef007a0fec1eb84a50152010c09f807706ad) (ReplayFast.packedGroup 6 0x71c00980be80130104001807d01c601448c49305236e007c001804100a24c1431591b71122462403e80e301da003c029804b007215bc02a87830172017400e845301420024024801724be032c0fc914f239a012c01c856f0082000c08a81270046076c3838024804702243ab8aa4802f014c020800300a2462402488910072003c07693050c5601742299117002e01f42778095007a00d401181f901121d5c3ae86c5168d0176028807d226a157c16140558006010402893050c52189c8db918900fa038c37c857480a3014402a80be80a700e400180410125012e0208039000601b4049809b00a604ec02e810d00960104047807a813701b404cc03900825412047c06d00a604ec02e810d009600e408980410006023c26380fd0f2604f40ca819b013212e472883a91cad02662c29192811f014c09d80390226021e0bb820880db014c09d805d00960104075805302760174086811300da4b24123406d8082000c029813b00ba043402580390226008c02a92b5260a1e7c06a80e906e101ae03d83930915018604f8fb480bb0304020800300ba01f4030405d8082029c11e824b05ee043402580530072044c00180fd07e6082403e80c901d201b489c95130aee05dc2608075020e3f1401393931f65012e086804a80570034015404b80a652bc074804b0efa010402980a901020034089800300ba029c11e951300c303441fb85852271012e006811301ae012c02ec1070086076a025c00d0082152402980a90076020405b8039014e092c3cf80d1019213b439481008047008c02584b9032606841d38f988097008c02e84b9032a399c9c98e62804701ac0118f55074e3d6a010c79b004100660018019008a021c025805100c1012e022804b0006023c05f409580a213bc982862b05b9006600180450096023c00c80ed01a202fc88b8263061e135a047c84302b20ff4178402380d6008c1d08f52810f03740254049809243cc75883a721b9012e01c8188803301143ea8003040a0144982862b121e4acc025800f0586026c05c82630031012e2d294f90c4e012a022c087000601a49418045020501de03b80c2810f0de408c407b825a04dc9c783a11f490086043802100f60e9c7594087a1ea43546b88eaa80f74e4c010405d9d0a3a0c9c98e86806300c40e4404d801a01fc026813108f60ea482b4031806211ec1d490868053003403f8028809700340259304806341fc9c9907a804b42340728199248e3eda004c797004a00240188e9b1d464e4c756403180620e841d390d6806343b46b890cc804b00240408085001a00e412d821c8027020405b92d10b0e13dc275810900aa054c89a4009813a002400980251d5a02142ea80391b6500961bc938f0102003422b8549263601ec0914013813a002413e82808013021c02e8099011e029404a929b20660de44518fc100120db4012884b109e468493780130b2202ec2cd80b119aa0b0c4218f5f1db240548f480310c8a189c0f19191064e1612009c8a300124a6c81983791f8200944289285002643b404983450b0e3c8c7af81172155025604a80a580ba42dc04ec0392a09021e02e809d216e4a7c043409d88ca03e400891910c4e02c423040999c4637fc32e80aa810f021c00340958cba54148cc801101624c1202ec05d011f3a4401c809480bb0e84047805d0132119400980930b0e3d740c983791f71026602e83a10b4a026400980d881334b44117405d8742001c00980950b2202c42d185a5108600247dc8005289a4a6c02e864d20620db4012884b109e468493781e319aa05fc1938f5d029210f204ac0030127464c939862703b1004e04080b709d6004c084859b0123464c939801d2991023e1d090ad010a430a043cfa9032e3a42041c4b5066d01de03b939307523d2a03bcf5508f63d3a035c1ad1ca9019e03f92c08093012474e83a121a5016e86490eb271a3afa02bc039001a01fc0a8805680b31a0c32c92d701ea463202bc00d00b50136006807f0252417200cc00d229e01fc00c865d0125006603f914f0031008e6b893931ca9008686f83a11d3d007e03f81cc803301640338082802702740a0400d8006026400980190002003404a807f00fa02fc065811d292623bc00f81330472040c052815301a6042200fc019001a047405f80c70132004c000807f027e007c3ce810a803f0a6416880dd020d006600c8095001a023a00cc085003e006403f8099012a015c230815d20f2416c09985171e1d007e00c807f0132025402b84610026003400f870903a23b84862879d04f61384054909d085a02b42f08c4c803f006404c809500ae118400f826121ca04cc149401f803201fc04c809500ae1184009800d21c242fc76d938d1d6a04cc3ce8f270152425c0568239048a40d409290188033004c006807f095a213409f401380fe0064009801f010a008402c401f8026006404c809500ae118403f808500d6016400f804d1d5a42dc9c690d6803f02dc04080950032007c084802311dd007e04281331e4a007c0d88fc480d7021400c807f20d9007e2ce813480270254035801f0132025402b84610122004c00c8087220d006604c809500ae118403f8019002601ac048801f031a1c3403b4091812a119c87180908033026405e80c50032021401080b2818b026403f8713010a00840c640bd80fe))) (q (ReplayFast.packedGroup 6 0x1c000804100060eec1df80690d2605c4068400d8dee0b6a003c00900021e740208039023200340a8800900021e7408c879b01ee1e5401c800f000e535c08d81ed019e1aba007c0010f3a1e540048041001e01ec01c8011098e021a008c0010f3a0024020800f002201ea006c041000200243ce8119001e01ec006807f008200e4000879b0006464c00883bb0b0a0e7a008c03900650036000879d0f2a0024020807f001a04ac0078039023224e43c5804f0f3603dc0018113000e02242b794d701fe0d146d980cf00220ef41db86f30376008a008c29700fe044c2b78757060a4524598400d80021e6c3ca921f00720024000879d02320104007807b032e0d143c5804f041200340938023076e2a72007c00900021e7408c804106f10036000804100121e6c1d0938f2169002e004804100021e7401040098012010401c91930006004400e8081016e00ec2c08091021213b489a400981020034000879b0f1601040048067014e00141df81ab017e00d4a2b941f079e0f4ca1680df020e0052004c0090016010400181c7017d002e000879b0f3a0104059400980021e6c3ce8041002602ca002c0010082000c05383bd005d0006002800d009600e42b7804106b6006c00786e3000600e4020804b0016001400f8001001a15bc0428521001202243e58107004a2a9c556840f06b64eb42a980b30daa075449e80a7154a1d3c40683b90c3900960058005001e1b8c0258085037607b499781d301e20df45a4400f809600e4002800d0ade01041ad8003007201040058005003e00040428009001e019400dc041000a003404280030072002c00f81bd2115003e00d800e803f02dc03c919324e600740088633226a157c2768108803743649c790a2801f439c37b8eba8003003c3c3800101ce002c002804b010a0056006911706160b9c0828f0f20f2010c15c400f800200e40208005001a003c31b808b03120054016801a802b009c11c875505ad003e007800b007200a403c80030029006e00080390082007c0024015811a497a007c005001600e4020804b0f0e54140148025001e133404280790012000c00a80cb020644d434083d103f2059c01f801a802b0014020800d002a0074050802b005b00e402080052a0a021400480b50346059a015c041000a0054006801d0142000401c801faa0a0214004801e804b000401c8041000a541401d8085001a002400185d7121e157c0808015003a02840124029800200e4020800b000a541401d8085001a002400184ed001e243c2af8101003a507c012c111003f022437481d0801f02dc03c81088003002c00280b700f21a0c00786f9099a042400580790012010400280590d06003c37c84cd0a0e45440838001007254143c38699009600342b7803b010a1484001890f0abe040430e801d283e044404481ed00b6025c3ab816b16f5003e020800b000a016400086a30d061e1c05b808500f2002401c80030f9603d407780890dfa13346258507028e157c00e80a2800b012c01c8029001e010400295050f2e1e1c00480eb004e029c00c823900c20e4c0f691eb012e05b4833400f800a1e5c00f8041001200e400295050f2e003c0758019808200e40ad400f8072010400295050012000c00c8029005a00bc007803703220092007c009000a00640208029014e002c3c387970d4600c402f8003005a00bc11c802700725414025875527c20b5c01582e7001d00c607a806301c100be2c29310805b00143c38019008200a405382390d3e1a8c1228027007254143cb87930016002402581eb27de53b4a9080df05a60ff402f8163005a0f1c17384850332003a015c195093a3d9a014c0050f2e007e020804b00ad006601c8041000a54143cb800901d500160048041000a04641bc807b0056010401c8009000a0064025807b023224e409e8efb009e0e4c1b591eb03762dea00cc04100720024002800300520114023802b00f5001601c804100121bdc018803d002e0014154801e800b00e402080090dee02240258005171a000c5c58553007a005c038835b0b2e233c407804704421ba4a0f8aa71da2043c23b4005809600e400280470add0016020835b0442010401e8009002e00640388031007210b486a804d20aa1e3c0508451047a0334017835f031e001201ec04900ea002c0378041001201cc01e808902e6012c01c80470ade07b404b805105221aeca6b80f70f060e4c0dd91ea80a32a9c0b6835b03623c5a024c03d00820124023941e809300f40058041008e4c447bb403d8012010401c86f7033200c2005c07d001500ae0cc813c801700ac05b803b0016010401c80030b0100ae005804100723bec0248051007a010401c800b1272001c004804b000600ac019802900d501460208379001500f601c803d0082541400540498132002a01ec00b0012010401c8003005601ec05b808100761602015c00b00721bda013c07f2005003e7c58f8908f63e1a005c0410012003c015800b004e1e5c03040379f363e6423d8f968017001c025803902ee002c2b74027808200240158031001e001c0cc80178442009a007c02b008200e4007801702b5007e0cf8076802f003c01c82a90012012c020801f002e00c2012cf451e8211ec7a1401f800e00240258041033e01dc00bc7970082015a007c041006e002602080030012) (q (ReplayFast.packedGroup 1 0x47f4041807901c60732002c00900021e7402080390006001c0078005014e00641db83bf001a15bc37b8017015e47aa007c00f000201043cd8056801f) (ReplayFast.packedGroup 0 0x400280410072000c049800a8003001400480010f3a01040018067075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38520 : (runProg 6 (evenMask 217) (s38520,get4 s38520 0) p38520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h76 h78 h79 h80 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z7534,(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z4402,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5367 u20 20),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2409 109),Z6556,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,Z7692,(R u65 Z130 65)⟩,⟨Z1116,Z4656,Z1116,Z1116⟩,⟨(R Z1817 u103 103),Z5532,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6829,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3823,Z7833,(R (R Z348 u79 79) u103 103)⟩,⟨Z1241,Z4853,Z1241,Z1241⟩,⟨Z1972,Z5796,Z1972,Z1972⟩,⟨(R (R Z2838 u103 103) u120 120),Z7092,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z554,(R Z4070 u76 76),Z554,Z554⟩,⟨Z1395,(R Z4997 u76 76),Z1395,Z1395⟩,⟨(R u108 Z2173 108),Z6212,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3083 124),Z7327,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,Z7567,(R u65 Z27 65)⟩,⟨Z985,Z4470,Z985,Z985⟩,⟨(R u93 Z1583 93),(R Z5406 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),(R Z6628 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3644,Z7736,(R Z189 u76 76)⟩,⟨Z1143,(R Z4737 u76 76),Z1143,Z1143⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨Z2664,Z6857,Z2664,Z2664⟩⟩,⟨⟨(R u16 Z367 16),Z3857,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1293 93),Z4892,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z7151 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R Z4103 u76 76),Z579,Z579⟩,⟨Z1425,(R Z5022 u76 76),Z1425,Z1425⟩,⟨(R u108 Z2222 108),Z6284,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3105,(R Z7352 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7635,(R u1 Z44 1)⟩,⟨Z1029,Z4527,Z1029,Z1029⟩,⟨(R Z1656 u80 80),Z5442,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),(R Z6708 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3707,Z7761,Z263⟩,⟨Z1175,(R Z4794 u20 20),Z1175,Z1175⟩,⟨Z1867,Z5666,Z1867,Z1867⟩,⟨Z2743,Z6887,Z2743,Z2743⟩⟩,⟨⟨(R Z401 u80 80),Z3885,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1342,(R (R Z4951 u20 20) u76 76),Z1342,Z1342⟩,⟨Z2069,Z6056,Z2069,Z2069⟩,⟨(R u124 Z2983 124),Z7238,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4276 u20 20),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1460 u76 76),(R Z5318 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2299 45),Z6412,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z7383,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7663,(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),Z4568,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1759,Z5488,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z6769,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3756,Z7787,(R u78 Z288 78)⟩,⟨Z1203,Z4824,Z1203,Z1203⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨(R Z2786 u120 120),(R Z7033 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z482 u14 14),Z4012,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1362,(R Z4970 u76 76),Z1362,Z1362⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R u124 Z3028 124),Z7284,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4327,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1497 93),(R Z5342 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6484,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,Z7507,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,Z7540,(R u1 Z12 1)⟩,⟨Z962,Z4420,Z962,Z962⟩,⟨(R u29 Z1554 29),(R Z5375 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩⟩,⟨⟨Z163,Z3596,Z7700,Z163⟩,⟨Z1122,Z4687,Z1122,Z1122⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6834,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3830,Z7844,(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1250 u120 120),Z4862,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨(R u56 Z2844 56),(R Z7106 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4079 u76 76),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1403,(R Z5003 u76 76),Z1403,Z1403⟩,⟨(R u108 Z2178 108),Z6228,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3087 124),Z7334,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z7583,(R u65 Z31 65)⟩,⟨Z1017,Z4492,Z1017,Z1017⟩,⟨Z1606,(R Z5417 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3656,(R Z7740 u64 64),(R Z193 u76 76)⟩,⟨Z1147,(R Z4741 u76 76),Z1147,Z1147⟩,⟨(R u108 Z1852 108),Z5602,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2681,Z6861,Z2681,Z2681⟩⟩,⟨⟨Z372,Z3873,Z372,Z372⟩,⟨Z1309,Z4903,Z1309,Z1309⟩,⟨(R u39 Z2034 39),Z5996,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2927 113),Z7165,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4115 u76 76),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5028 u76 76),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2235,Z6356,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7357,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7643,(R u65 Z64 65)⟩,⟨Z1033,Z4532,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5449,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3716,(R Z7768 u64 64),Z270⟩,⟨Z1181,Z4803,Z1181,Z1181⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5679,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2754,Z6951,Z2754,Z2754⟩⟩,⟨⟨Z406,(R Z3976 u76 76),Z406,Z406⟩,⟨Z1348,(R Z4955 u76 76),Z1348,Z1348⟩,⟨(R (R Z2079 u103 103) u120 120),Z6072,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R Z7247 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4288 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),(R Z5325 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7390,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,Z7673,(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5498,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6774,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3762,(R Z7795 u64 64),(R u78 Z293 78)⟩,⟨(R u56 Z1216 56),Z4829,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1949,Z5736,Z1949,Z1949⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7060,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4030,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1369,(R Z4977 u76 76),Z1369,Z1369⟩,⟨Z2154,Z6152,Z2154,Z2154⟩,⟨(R u124 Z3032 124),(R Z7291 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z922,Z4336,Z922,Z922⟩,⟨(R u29 Z1502 29),(R Z5347 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6500,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,(R Z7511 u64 64),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7544,(R u65 Z19 65)⟩,⟨Z970,Z4432,Z970,Z970⟩,⟨(R u29 Z1564 29),(R Z5381 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2472 108),Z6592,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z167 u20 20),Z3619,(R Z7711 u64 64),(R Z167 u20 20)⟩,⟨Z1132,Z4704,Z1132,Z1132⟩,⟨Z1830,Z5554,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z3845,(R Z7848 u64 64),Z356⟩,⟨Z1254,Z4871,Z1254,Z1254⟩,⟨(R u39 Z1987 39),Z5845,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2852 56),Z7123,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4087 u76 76),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,(R Z5010 u76 76),Z1409,Z1409⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨(R u124 Z3091 124),Z7339,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3430,Z7607,(R u1 Z36 1)⟩,⟨Z1021,Z4507,Z1021,Z1021⟩,⟨Z1637,Z5430,Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z6683,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7745,(R u65 Z226 65)⟩,⟨Z1155,(R Z4746 u76 76),Z1155,Z1155⟩,⟨Z1857,Z5623,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6872,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z3877,Z385,Z385⟩,⟨Z1321,(R (R Z4940 u20 20) u76 76),Z1321,Z1321⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6016,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2942,Z7180,Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4253 u20 20),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u124 Z1443 124),(R Z5045 u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2273 108),Z6371,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7365,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7648,(R u65 Z68 65)⟩,⟨Z1037,Z4536,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6754,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3722,Z7773,Z277⟩,⟨Z1193,Z4811,Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z5701,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,Z7001,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3994,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z4960 u76 76),Z1353,Z1353⟩,⟨Z2083,Z6096,Z2083,Z2083⟩,⟨Z3011,Z7252,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4296 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),(R Z5331 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7492,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7679,(R u65 Z116 65)⟩,⟨Z1095,Z4603,Z1095,Z1095⟩,⟨(R u39 Z1782 39),Z5516,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2576 49),Z6798,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3773,Z7805,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1228,Z4839,Z1228,Z1228⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u39 Z2803 39),Z7083,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z509 u76 76),Z4043,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1383,(R Z4981 u76 76),Z1383,Z1383⟩,⟨(R Z2158 u44 44),Z6172,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3041,Z7310,Z3041,Z3041⟩⟩,⟨⟨Z926,Z4362,Z926,Z926⟩,⟨(R u29 Z1509 29),(R Z5356 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6520,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3302 124),Z7517,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z7557,(R u65 Z23 65)⟩,⟨Z980,Z4452,Z980,Z980⟩,⟨(R u29 Z1568 29),(R Z5388 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6612,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3635,Z7725,Z179⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨(R Z1840 u44 44),Z5579,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,Z6848,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z362 16),Z3850,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),Z4884,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5960,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7140,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4096 u76 76),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1413,(R Z5015 u76 76),Z1413,Z1413⟩,⟨(R (R Z2212 u44 44) u47 47),Z6264,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u124 Z3096 124),Z7344,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7626 u64 64),(R u1 Z40 1)⟩,⟨Z1025,Z4518,Z1025,Z1025⟩,⟨Z1650,Z5434,Z1650,Z1650⟩,⟨(R u113 Z2515 113),Z6692,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3682,Z7756,(R Z244 u77 77)⟩,⟨Z1165,(R Z4787 u20 20),Z1165,Z1165⟩,⟨(R u108 Z1861 108),Z5646,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2731,(R Z6877 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨Z1328,(R (R Z4945 u20 20) u76 76),Z1328,Z1328⟩,⟨(R u56 Z2044 56),Z6032,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2970 u60 60),Z7203,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4262 u20 20),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1450,(R Z5056 u76 76),Z1450,Z1450⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6396,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3181 u64 64),Z7372,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z7655,Z88⟩,⟨Z1041,Z4550,Z1041,Z1041⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6759,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3737,Z7783,(R u78 Z284 78)⟩,⟨Z1198,Z4816,Z1198,Z1198⟩,⟨Z1936,Z5712,Z1936,Z1936⟩,⟨(R Z2782 u120 120),Z7022,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4006,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1357,(R Z4966 u76 76),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6115,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u60 60),(R Z7264 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨(R u93 Z1490 93),(R Z5338 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6464,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,Z7502,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7684 u64 64),(R u65 Z126 65)⟩,⟨Z1108,Z4616,Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5523,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6821,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3797,Z7809,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1233,Z4844,Z1233,Z1233⟩,⟨Z1966,Z5759,Z1966,Z1966⟩,⟨(R (R Z2834 u103 103) u120 120),Z7087,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z522,(R (R Z4058 u20 20) u76 76),Z522,Z522⟩,⟨Z1391,(R Z4990 u76 76),Z1391,Z1391⟩,⟨(R u108 Z2164 108),Z6192,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3079 124),Z7315,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z932,Z4374,Z932,Z932⟩,⟨(R u93 Z1530 93),(R Z5362 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6536,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3314 u120 120),Z7525,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z7535,(R u1 Z5 1)⟩,⟨(R Z958 u20 20),Z4404,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5368 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z6560,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z141,Z3591,(R Z7696 u64 64),Z141⟩,⟨Z1117,Z4671,Z1117,Z1117⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6830,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3826,Z7835,(R Z349 u103 103)⟩,⟨Z1244,Z4854,Z1244,Z1244⟩,⟨Z1973,Z5797,Z1973,Z1973⟩,⟨(R Z2839 u103 103),Z7093,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z558,(R Z4074 u76 76),Z558,Z558⟩,⟨Z1396,(R Z5000 u76 76),Z1396,Z1396⟩,⟨(R u108 Z2175 108),Z6216,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7331 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z7570,(R u65 Z28 65)⟩,⟨Z986,Z4476,Z986,Z986⟩,⟨(R u93 Z1590 93),(R Z5407 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),Z6656,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z190,Z3647,Z7737,Z190⟩,⟨Z1144,(R Z4738 u76 76),Z1144,Z1144⟩,⟨(R u108 Z1849 108),Z5593,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u124 Z2669 124),Z6858,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u16 Z368 16),Z3861,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1299 93),Z4893,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2031 39),Z5984,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2902 49),Z7158,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4104 u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1434 u20 20),(R Z5023 u76 76),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u108 Z2223 108),Z6288,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7353,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7638,(R u1 Z45 1)⟩,⟨Z1030,Z4528,Z1030,Z1030⟩,⟨(R Z1657 u80 80),Z5443,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6712 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z266,Z3708,(R Z7762 u64 64),Z266⟩,⟨Z1177,Z4799,Z1177,Z1177⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨(R u56 Z2748 56),Z6947,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z403 u80 80),Z3886,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1343,(R Z4952 u76 76),Z1343,Z1343⟩,⟨Z2071,Z6060,Z2071,Z2071⟩,⟨(R u124 Z2984 124),Z7239,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4277 u20 20),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1468 29),(R Z5320 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6416,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,Z7384,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,Z7664,(R u1 Z99 1)⟩,⟨(R u29 Z1062 29),Z4572,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z6770,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3758,Z7789,Z289⟩,⟨(R u56 Z1205 56),Z4825,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1945,Z5723,Z1945,Z1945⟩,⟨Z2787,Z7039,Z2787,Z2787⟩⟩,⟨⟨Z483,Z4014,Z483,Z483⟩,⟨Z1364,(R Z4972 u76 76),Z1364,Z1364⟩,⟨Z2144,Z6136,Z2144,Z2144⟩,⟨(R u124 Z3029 124),Z7285,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4328,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5343 u20 20),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2331 45),Z6488,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7508,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3331,Z7541,(R u1 Z14 1)⟩,⟨Z967,Z4422,Z967,Z967⟩,⟨(R u29 Z1555 29),(R Z5376 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6580,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z164 u20 20),Z3613,(R Z7704 u64 64),(R Z164 u20 20)⟩,⟨Z1125,Z4691,Z1125,Z1125⟩,⟨Z1824,Z5542,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6835,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3837,(R Z7845 u64 64),Z353⟩,⟨(R Z1251 u120 120),Z4863,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1978 39),Z5810,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2846 56),Z7114,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4080 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1406,(R Z5005 u76 76),Z1406,Z1406⟩,⟨Z2180,(R Z6232 u64 64),Z2180,Z2180⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7335,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z7588,(R u65 Z32 65)⟩,⟨Z1018,Z4494,Z1018,Z1018⟩,⟨(R u16 Z1618 16),Z5420,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3671,Z7742,Z194⟩,⟨Z1148,(R Z4742 u76 76),Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z5603,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z1311,(R (R Z4937 u20 20) u76 76),Z1311,Z1311⟩,⟨(R u39 Z2035 39),Z6000,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),(R Z7166 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4116 u76 76),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5037 u76 76),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2241,Z6360,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7361 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7644,(R u65 Z65 65)⟩,⟨Z1034,Z4533,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6747 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3718,Z7770,(R Z273 u14 14)⟩,⟨Z1182,Z4804,Z1182,Z1182⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5693,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2768,Z6974,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),(R Z3986 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z4956 u76 76),Z1349,Z1349⟩,⟨(R (R Z2080 u103 103) u120 120),Z6080,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2990,Z7248,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4290 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),(R Z5328 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7391 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,Z7674,(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4595,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6775,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3763,(R Z7796 u64 64),Z296⟩,⟨(R u56 Z1217 56),Z4832,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1951,Z5738,Z1951,Z1951⟩,⟨(R u56 Z2796 56),Z7064,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u78 Z502 78),Z4031,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1370,(R Z4978 u76 76),Z1370,Z1370⟩,⟨Z2155,Z6156,Z2155,Z2155⟩,⟨(R u124 Z3034 124),Z7307,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z923,Z4350,Z923,Z923⟩,⟨(R u29 Z1504 29),(R Z5352 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6504,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3296 124),Z7512,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R Z7545 u64 64),(R u65 Z20 65)⟩,⟨Z971,Z4444,Z971,Z971⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5383 u20 20),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u108 Z2473 108),Z6596,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z173,Z3620,Z7718,Z173⟩,⟨Z1133,Z4706,Z1133,Z1133⟩,⟨Z1831,Z5558,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6845,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3847,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1255 29),Z4874,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1989 39),Z5846,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2853 56),Z7132,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z567,(R Z4088 u76 76),Z567,Z567⟩,⟨Z1410,(R Z5011 u76 76),Z1410,Z1410⟩,⟨Z2209,Z6252,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7341,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z7618,(R u1 Z37 1)⟩,⟨Z1022,Z4510,Z1022,Z1022⟩,⟨Z1641,Z5431,Z1641,Z1641⟩,⟨(R u113 Z2512 113),Z6684,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7746,(R u65 Z227 65)⟩,⟨Z1158,(R Z4749 u76 76),Z1158,Z1158⟩,⟨(R u108 Z1858 108),Z5632,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2714 113),(R Z6873 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,⟨Z1322,(R (R Z4941 u20 20) u76 76),Z1322,Z1322⟩,⟨(R u39 Z2039 39),Z6020,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2946,Z7183,Z2946,Z2946⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4254 u20 20),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1444,(R Z5046 u76 76),Z1444,Z1444⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6372,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3158,Z7366,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R Z7651 u64 64),(R u65 Z69 65)⟩,⟨Z1038,Z4546,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6755,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3724,Z7774,(R u78 Z281 78)⟩,⟨Z1195,Z4813,Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z5708,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z7004,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z4961 u76 76),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R Z6100 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,Z7257,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4306 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),(R Z5333 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6452,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3237 u47 47),Z7493,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7680,(R u65 Z117 65)⟩,⟨Z1098,Z4604,Z1098,Z1098⟩,⟨(R u39 Z1783 39),Z5520,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),Z6809,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3774,Z7806,(R u39 Z310 39)⟩,⟨Z1229,Z4840,Z1229,Z1229⟩,⟨Z1961,Z5746,Z1961,Z1961⟩,⟨(R u39 Z2807 39),Z7084,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,⟨Z1386,(R Z4982 u76 76),Z1386,Z1386⟩,⟨(R Z2159 u44 44),Z6180,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3042,Z7311,Z3042,Z3042⟩⟩,⟨⟨Z927,Z4364,Z927,Z927⟩,⟨(R u93 Z1527 93),(R Z5357 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6524,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3303 124),Z7520,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,Z7558,(R u65 Z24 65)⟩,⟨Z982,Z4462,Z982,Z982⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5389 u20 20),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2492 49),Z6616,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z183,Z3639,(R Z7726 u64 64),Z183⟩,⟨Z1139,Z4731,Z1139,Z1139⟩,⟨Z1845,Z5580,Z1845,Z1845⟩,⟨(R (R Z2652 u20 20) u60 60),Z6851,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z364 16),Z3854,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1286 93),Z4887,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5964,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7146,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z573,(R Z4099 u76 76),Z573,Z573⟩,⟨Z1414,(R Z5016 u76 76),Z1414,Z1414⟩,⟨(R u108 Z2217 108),Z6272,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7345,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R Z7629 u64 64),(R u1 Z41 1)⟩,⟨Z1026,Z4519,Z1026,Z1026⟩,⟨(R Z1653 u80 80),Z5437,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3684,Z7757,Z247⟩,⟨Z1167,(R Z4789 u20 20),Z1167,Z1167⟩,⟨(R u108 Z1862 108),Z5653,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2734,(R Z6880 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z395,Z3882,Z395,Z395⟩,⟨Z1330,(R (R Z4946 u20 20) u76 76),Z1330,Z1330⟩,⟨(R u56 Z2046 56),Z6036,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2973 124),Z7206,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4266 u20 20),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u124 Z1452 124),(R Z5314 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6400 u64 64),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3182 u64 64),Z7373,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R Z7659 u64 64),(R u1 Z89 1)⟩,⟨Z1042,Z4551,Z1042,Z1042⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6763 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3738,Z7784,Z285⟩,⟨Z1199,Z4819,Z1199,Z1199⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨(R Z2783 u120 120),Z7027,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,⟨Z1358,(R Z4967 u76 76),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6120,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3021 u60 60),Z7266,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z900,Z4318,Z900,Z900⟩,⟨(R u93 Z1492 93),(R Z5339 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6472,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7503,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,Z7688,(R u65 Z127 65)⟩,⟨Z1111,Z4619,Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5526,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6823,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z329,Z3799,Z7810,Z329⟩,⟨Z1235,Z4847,Z1235,Z1235⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R Z2835 u120 120),Z7089,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z528,(R Z4062 u76 76),Z528,Z528⟩,⟨Z1392,(R Z4991 u76 76),Z1392,Z1392⟩,⟨(R u108 Z2165 108),Z6196,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3080 124),Z7318,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z933,Z4378,Z933,Z933⟩,⟨(R u93 Z1531 93),(R Z5363 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6540,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7526,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7536,(R u1 Z6 1)⟩,⟨(R Z959 u20 20),Z4414,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5371 u20 20),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2420 109),Z6564,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z159,Z3594,Z7697,Z159⟩,⟨Z1118,Z4675,Z1118,Z1118⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6831,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3827,(R Z7836 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1248,Z4857,Z1248,Z1248⟩,⟨Z1974,Z5805,Z1974,Z1974⟩,⟨(R u56 Z2841 56),(R Z7094 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4075 u76 76),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1400,(R Z5001 u76 76),Z1400,Z1400⟩,⟨(R u108 Z2176 108),Z6220,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3085 124),Z7332,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,Z7573,(R u65 Z29 65)⟩,⟨Z988,Z4478,Z988,Z988⟩,⟨(R u93 Z1592 93),(R Z5410 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6660,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3649,Z7738,(R Z191 u76 76)⟩,⟨Z1145,(R Z4739 u76 76),Z1145,Z1145⟩,⟨Z1850,Z5597,Z1850,Z1850⟩,⟨(R u124 Z2674 124),Z6859,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3866,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,Z4896,Z1304,Z1304⟩,⟨(R u39 Z2032 39),Z5988,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2916,(R Z7162 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z714 78),(R Z4113 u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5024 u76 76),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2224 108),(R Z6292 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7354,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7641,(R u65 Z62 65)⟩,⟨Z1031,Z4530,Z1031,Z1031⟩,⟨(R Z1658 u80 80),Z5444,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,Z6742,Z2522,Z2522⟩⟩,⟨⟨(R Z268 u14 14),Z3710,(R Z7765 u64 64),(R Z268 u14 14)⟩,⟨Z1179,Z4800,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5671,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),Z6948,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z3974 u76 76),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1344,(R Z4953 u76 76),Z1344,Z1344⟩,⟨Z2074,Z6064,Z2074,Z2074⟩,⟨(R u124 Z2985 124),Z7240,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4280 u20 20),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1470 29),(R Z5321 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2309 45),Z6420,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3207,(R Z7387 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7665,(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,Z5493,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6771,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3759,(R Z7790 u64 64),(R u78 Z290 78)⟩,⟨(R u56 Z1210 56),Z4826,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1946,Z5732,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7054,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z485 u14 14),Z4022,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1367,(R Z4973 u76 76),Z1367,Z1367⟩,⟨Z2145,Z6140,Z2145,Z2145⟩,⟨(R u124 Z3030 124),(R Z7286 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z920,Z4332,Z920,Z920⟩,⟨Z1500,(R Z5345 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z6492 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3291 124),Z7509,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,Z7542,(R u1 Z16 1)⟩,⟨Z968,Z4426,Z968,Z968⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5377 u20 20),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u108 Z2466 108),Z6584,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3614,Z7706,(R Z165 u20 20)⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨Z1825,Z5546,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z6838 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3842,Z7846,Z354⟩,⟨(R Z1252 u120 120),Z4866,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z1983 39),Z5816,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2847 56),Z7116,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4083 u76 76),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1407,(R Z5006 u76 76),Z1407,Z1407⟩,⟨Z2182,Z6244,Z2182,Z2182⟩,⟨(R u124 Z3089 124),Z7337,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z7592,(R u65 Z34 65)⟩,⟨Z1019,Z4496,Z1019,Z1019⟩,⟨(R u16 Z1623 16),Z5421,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2509 113),Z6676,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,Z7743,(R u1 Z195 1)⟩,⟨Z1151,(R Z4744 u76 76),Z1151,Z1151⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨Z2705,Z6869,Z2705,Z2705⟩⟩,⟨⟨Z382,Z3875,Z382,Z382⟩,⟨Z1316,(R (R Z4938 u20 20) u76 76),Z1316,Z1316⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6008,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2933 113),(R Z7169 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4118 u76 76),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1440,(R Z5041 u76 76),Z1440,Z1440⟩,⟨(R u108 Z2269 108),Z6364,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7362,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z7646,(R u65 Z66 65)⟩,⟨Z1035,Z4534,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6748,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3719,Z7771,(R u78 Z275 78)⟩,⟨Z1184,Z4807,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5696,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6987,Z2769,Z2769⟩⟩,⟨⟨(R Z429 u13 13),(R Z3988 u20 20),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1350,(R Z4957 u76 76),Z1350,Z1350⟩,⟨(R (R Z2081 u103 103) u120 120),Z6084,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2997,Z7249,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4292 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5329 u20 20),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),Z6440,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7397 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R Z7677 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),Z5502,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,(R Z6778 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z300,Z3765,Z7803,Z300⟩,⟨(R u56 Z1221 56),Z4833,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7067 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4032,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1380,(R Z4979 u76 76),Z1380,Z1380⟩,⟨Z2156,Z6164,Z2156,Z2156⟩,⟨(R u124 Z3035 124),Z7308,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z924,Z4351,Z924,Z924⟩,⟨(R u29 Z1505 29),(R Z5353 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3297 124),Z7513,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7552,(R u65 Z21 65)⟩,⟨Z972,Z4450,Z972,Z972⟩,⟨(R u29 Z1566 29),(R Z5384 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2478 108),(R Z6600 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z174,Z3632,(R Z7722 u64 64),Z174⟩,⟨Z1134,Z4707,Z1134,Z1134⟩,⟨Z1834,Z5567,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6846,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3848,Z359,Z359⟩,⟨(R u29 Z1260 29),Z4875,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1990 39),Z5868,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2856 56),(R Z7136 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z568,(R Z4094 u76 76),Z568,Z568⟩,⟨Z1411,(R Z5012 u76 76),Z1411,Z1411⟩,⟨(R (R Z2210 u44 44) u47 47),Z6256,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7342 u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7623,(R u1 Z38 1)⟩,⟨Z1023,Z4515,Z1023,Z1023⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨(R u113 Z2513 113),(R Z6687 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R Z7747 u64 64),(R u65 Z232 65)⟩,⟨Z1160,(R Z4750 u76 76),Z1160,Z1160⟩,⟨(R u108 Z1859 108),Z5633,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2719 113),Z6874,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z3879,Z389,Z389⟩,⟨Z1323,(R (R Z4942 u20 20) u76 76),Z1323,Z1323⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6024,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2953,Z7185,Z2953,Z2953⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4256 u20 20),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u124 Z1446 124),(R Z5049 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6380,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3179 u64 64),(R Z7369 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7652,(R u65 Z70 65)⟩,⟨Z1039,Z4547,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6756,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3733,(R Z7775 u64 64),(R u78 Z282 78)⟩,⟨Z1196,Z4814,Z1196,Z1196⟩,⟨Z1924,Z5710,Z1924,Z1924⟩,⟨Z2779,Z7011,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z4964 u76 76),Z1355,Z1355⟩,⟨(R u45 Z2095 45),Z6104,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3015,Z7259,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4310 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1488 93),(R Z5334 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6456,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z7497,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7681 u64 64),(R u65 Z118 65)⟩,⟨Z1101,Z4614,Z1101,Z1101⟩,⟨Z1789,Z5521,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6819,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3793,(R Z7807 u64 64),(R u15 Z314 15)⟩,⟨Z1230,Z4842,Z1230,Z1230⟩,⟨Z1962,Z5752,Z1962,Z1962⟩,⟨Z2828,Z7085,Z2828,Z2828⟩⟩,⟨⟨(R u15 Z518 15),Z4047,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1388,(R Z4985 u76 76),Z1388,Z1388⟩,⟨(R Z2160 u44 44),Z6184,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3044,Z7312,Z3044,Z3044⟩⟩,⟨⟨Z930,Z4366,Z930,Z930⟩,⟨(R u93 Z1528 93),(R Z5358 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6528,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3306,Z7522,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7559,(R u65 Z25 65)⟩,⟨Z983,Z4466,Z983,Z983⟩,⟨(R u93 Z1580 93),(R Z5397 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z6620,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z186,Z3641,(R Z7729 u64 64),Z186⟩,⟨Z1140,(R (R Z4735 u20 20) u76 76),Z1140,Z1140⟩,⟨(R u108 Z1846 108),Z5587,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2662 124),Z6854,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z365,Z3855,Z365,Z365⟩,⟨(R u93 Z1287 93),Z4888,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5968,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7147,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4101 u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,(R Z5019 u76 76),Z1416,Z1416⟩,⟨(R u108 Z2219 108),Z6276,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7348,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7633,(R u1 Z42 1)⟩,⟨Z1027,Z4520,Z1027,Z1027⟩,⟨Z1654,Z5438,Z1654,Z1654⟩,⟨(R u113 Z2517 113),(R Z6700 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z250,Z3686,(R Z7758 u64 64),Z250⟩,⟨Z1170,(R Z4790 u20 20),Z1170,Z1170⟩,⟨Z1863,Z5657,Z1863,Z1863⟩,⟨(R u56 Z2736 56),(R Z6882 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z398,Z3883,Z398,Z398⟩,⟨Z1335,(R (R Z4947 u20 20) u76 76),Z1335,Z1335⟩,⟨(R u56 Z2047 56),Z6040,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2976 124),Z7207,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z4268 u20 20),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u124 Z1454 124),(R Z5315 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6404,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3183,Z7375,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,Z7661,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4556,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z5479,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6766,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3739,Z7785,Z286⟩,⟨Z1200,Z4820,Z1200,Z1200⟩,⟨Z1940,Z5716,Z1940,Z1940⟩,⟨(R Z2784 u120 120),Z7029,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,⟨Z1359,(R Z4968 u76 76),Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z6124,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),Z7267,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z901,Z4322,Z901,Z901⟩,⟨(R u93 Z1493 93),(R Z5340 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6476,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3259,Z7504,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,Z7689,(R u65 Z128 65)⟩,⟨Z1112,Z4651,Z1112,Z1112⟩,⟨(R Z1814 u103 103),Z5527,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6825,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z332,Z3800,(R Z7811 u64 64),Z332⟩,⟨Z1238,Z4849,Z1238,Z1238⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),Z7090,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4064 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,(R Z4992 u76 76),Z1393,Z1393⟩,⟨(R u108 Z2166 108),Z6200,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7320,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z934,Z4382,Z934,Z934⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5364 u20 20),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6548,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R Z7538 u64 64),(R u1 Z11 1)⟩,⟨(R Z960 u20 20),Z4418,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1553,(R Z5373 u20 20),Z1553,Z1553⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6568 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R Z162 u20 20),Z3595,Z7699,(R Z162 u20 20)⟩,⟨Z1119,Z4676,Z1119,Z1119⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3829,(R Z7839 u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z1249 u120 120),Z4859,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨(R u56 Z2843 56),Z7095,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4078 u76 76),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1401,(R Z5002 u76 76),Z1401,Z1401⟩,⟨(R u108 Z2177 108),Z6224,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7333,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3410,Z7576,(R u65 Z30 65)⟩,⟨Z1016,Z4487,Z1016,Z1016⟩,⟨(R u93 Z1594 93),(R Z5411 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6664,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3651,Z7739,(R Z192 u76 76)⟩,⟨Z1146,(R Z4740 u76 76),Z1146,Z1146⟩,⟨Z1851,Z5598,Z1851,Z1851⟩,⟨(R Z2677 u120 120),Z6860,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),Z3868,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5992,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2921 113),Z7163,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4114 u76 76),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5027 u76 76),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2225 108),Z6352,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7356,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R Z7642 u64 64),(R u65 Z63 65)⟩,⟨Z1032,Z4531,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5448,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6743,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3712,(R Z7767 u64 64),(R Z269 u14 14)⟩,⟨Z1180,Z4802,Z1180,Z1180⟩,⟨(R u45 Z1880 45),Z5675,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2750 56),Z6950,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z405 u80 80),(R Z3975 u76 76),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,(R Z4954 u76 76),Z1347,Z1347⟩,⟨(R (R Z2077 u103 103) u120 120),Z6068,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),Z7243,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4286 u20 20),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1473 29),(R Z5322 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6428,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3208,Z7388,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R Z7666 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5497,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6773,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3760,(R Z7793 u64 64),(R u78 Z291 78)⟩,⟨(R u56 Z1211 56),Z4828,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1948,Z5733,Z1948,Z1948⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7056,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u78 Z491 78),Z4027,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1368,(R Z4974 u76 76),Z1368,Z1368⟩,⟨Z2146,Z6148,Z2146,Z2146⟩,⟨(R u124 Z3031 124),(R Z7289 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z921,Z4334,Z921,Z921⟩,⟨(R u29 Z1501 29),(R Z5346 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z7510,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7543,(R u1 Z18 1)⟩,⟨Z969,Z4427,Z969,Z969⟩,⟨(R u29 Z1557 29),(R Z5380 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2467 108),Z6588,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3615,Z7707,(R Z166 u20 20)⟩,⟨Z1131,Z4703,Z1131,Z1131⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6840,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3843,(R Z7847 u64 64),(R u16 Z355 16)⟩,⟨(R Z1253 u120 120),Z4867,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 Z1984 39),Z5842,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2850 56),(R Z7117 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4086 u76 76),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1408,(R Z5007 u76 76),Z1408,Z1408⟩,⟨Z2187,Z6247,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7338,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3427,Z7600,Z35⟩,⟨Z1020,Z4506,Z1020,Z1020⟩,⟨(R Z1628 u64 64),Z5426,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2510 113),Z6680,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,Z7744,(R u65 Z221 65)⟩,⟨Z1154,(R Z4745 u76 76),Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z5620,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z3876,Z383,Z383⟩,⟨Z1319,(R (R Z4939 u20 20) u76 76),Z1319,Z1319⟩,⟨(R u39 Z2037 39),Z6012,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2934 113),Z7177,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4119 u76 76),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1441,(R Z5042 u76 76),Z1441,Z1441⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6368,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,Z7647,(R u65 Z67 65)⟩,⟨Z1036,Z4535,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6753,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z276,Z3721,Z7772,Z276⟩,⟨Z1187,Z4808,Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5700,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6996,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R Z4959 u76 76),Z1351,Z1351⟩,⟨(R Z2082 u120 120),Z6092,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4294 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5330 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7489,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,Z7678,(R u65 Z115 65)⟩,⟨Z1091,Z4602,Z1091,Z1091⟩,⟨(R u39 Z1772 39),Z5508,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨Z2575,Z6794,Z2575,Z2575⟩⟩,⟨⟨(R u15 Z308 15),Z3767,Z7804,(R u15 Z308 15)⟩,⟨(R Z1222 u20 20),Z4836,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1957,Z5742,Z1957,Z1957⟩,⟨(R u39 Z2801 39),Z7082,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u78 Z504 78),Z4042,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1381,(R Z4980 u76 76),Z1381,Z1381⟩,⟨(R Z2157 u44 44),(R Z6168 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3038,Z7309,Z3038,Z3038⟩⟩,⟨⟨Z925,Z4352,Z925,Z925⟩,⟨(R u29 Z1507 29),(R Z5354 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3300,Z7514,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7553,(R u65 Z22 65)⟩,⟨Z979,Z4451,Z979,Z979⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5385 u20 20),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R Z2485 u80 80),Z6608,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z177,Z3633,Z7723,Z177⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨Z1837,Z5576,Z1837,Z1837⟩,⟨Z2626,(R Z6847 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z360,Z3849,Z360,Z360⟩,⟨(R u29 Z1261 29),Z4883,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1996 39),Z5956,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2859 56),Z7137,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4095 u76 76),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1412,(R Z5014 u76 76),Z1412,Z1412⟩,⟨(R (R Z2211 u44 44) u47 47),Z6260,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7343,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z7625,(R u1 Z39 1)⟩,⟨Z1024,Z4516,Z1024,Z1024⟩,⟨Z1647,Z5433,Z1647,Z1647⟩,⟨(R u113 Z2514 113),(R Z6688 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7754,(R u65 Z233 65)⟩,⟨Z1164,(R Z4785 u20 20),Z1164,Z1164⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6876,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,⟨Z1327,(R (R Z4943 u20 20) u76 76),Z1327,Z1327⟩,⟨(R u56 Z2042 56),(R Z6028 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,(R Z7187 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4258 u20 20),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u124 Z1448 124),(R Z5050 u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6392,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R Z3180 u64 64),Z7371,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7654,(R u65 Z71 65)⟩,⟨Z1040,Z4548,Z1040,Z1040⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6758,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3735,Z7782,Z283⟩,⟨Z1197,Z4815,Z1197,Z1197⟩,⟨Z1930,Z5711,Z1930,Z1930⟩,⟨(R Z2781 u120 120),Z7012,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z4965 u76 76),Z1356,Z1356⟩,⟨(R u45 Z2096 45),Z6108,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3018,Z7260,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4312 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5335 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6460,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,Z7501,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7682,(R u65 Z125 65)⟩,⟨Z1107,Z4615,Z1107,Z1107⟩,⟨Z1811,Z5522,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z6820,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3794,Z7808,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1232,Z4843,Z1232,Z1232⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨Z2831,Z7086,Z2831,Z2831⟩⟩,⟨⟨(R u15 Z519 15),Z4048,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,(R Z4986 u76 76),Z1390,Z1390⟩,⟨(R Z2162 u44 44),Z6188,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3051,Z7314,Z3051,Z3051⟩⟩,⟨⟨Z931,Z4367,Z931,Z931⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5361 u20 20),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2361 109),(R Z6532 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3309 124),Z7523,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R Z7560 u64 64),(R u65 Z26 65)⟩,⟨Z984,Z4467,Z984,Z984⟩,⟨(R u93 Z1581 93),(R Z5401 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3642,Z7733,(R Z188 u76 76)⟩,⟨Z1142,(R Z4736 u76 76),Z1142,Z1142⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u124 Z2663 124),(R Z6855 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z366,Z3856,Z366,Z366⟩,⟨(R u93 Z1292 93),Z4889,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5976,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7148,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4102 u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,(R Z5020 u76 76),Z1419,Z1419⟩,⟨(R u108 Z2220 108),Z6280,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3100 124),Z7349,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7634,(R u1 Z43 1)⟩,⟨Z1028,Z4526,Z1028,Z1028⟩,⟨(R Z1655 u80 80),Z5441,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6704,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z257,Z3688,Z7759,Z257⟩,⟨Z1172,(R Z4793 u20 20),Z1172,Z1172⟩,⟨(R u108 Z1864 108),Z5658,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2742,(R Z6883 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R Z400 u80 80),Z3884,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1341,(R (R Z4950 u20 20) u76 76),Z1341,Z1341⟩,⟨Z2067,Z6052,Z2067,Z2067⟩,⟨Z2979,(R Z7237 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4270 u20 20),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u124 Z1457 124),(R Z5317 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2298 45),Z6408,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R Z7376 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,Z7662,(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z4567,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1737,Z5480,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6768,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3741,(R Z7786 u64 64),(R u78 Z287 78)⟩,⟨Z1201,Z4821,Z1201,Z1201⟩,⟨Z1941,Z5719,Z1941,Z1941⟩,⟨Z2785,(R Z7030 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z475,Z4011,Z475,Z475⟩,⟨Z1360,(R Z4969 u76 76),Z1360,Z1360⟩,⟨Z2133,Z6128,Z2133,Z2133⟩,⟨(R u124 Z3026 124),Z7278,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4326,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1495 93),(R Z5341 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6480,Z2329,Z2329⟩,⟨Z3260,Z7506,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z7691,(R u65 Z129 65)⟩,⟨Z1114,Z4655,Z1114,Z1114⟩,⟨Z1815,Z5531,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R Z6828 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3806,(R Z7814 u64 64),(R Z347 u79 79)⟩,⟨Z1239,Z4850,Z1239,Z1239⟩,⟨Z1971,Z5782,Z1971,Z1971⟩,⟨(R (R Z2837 u103 103) u120 120),Z7091,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z536,(R Z4066 u76 76),Z536,Z536⟩,⟨Z1394,(R Z4993 u76 76),Z1394,Z1394⟩,⟨Z2171,Z6204,Z2171,Z2171⟩,⟨(R u124 Z3082 124),Z7323,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z936,Z4384,Z936,Z936⟩,⟨(R u93 Z1533 93),(R Z5366 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6552,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38520 ok38520)
