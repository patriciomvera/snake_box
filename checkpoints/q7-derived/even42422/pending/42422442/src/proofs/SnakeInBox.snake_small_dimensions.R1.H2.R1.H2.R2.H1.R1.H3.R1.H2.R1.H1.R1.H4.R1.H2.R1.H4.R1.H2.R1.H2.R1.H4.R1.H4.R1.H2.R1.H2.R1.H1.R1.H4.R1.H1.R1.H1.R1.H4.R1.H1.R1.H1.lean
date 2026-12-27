import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 7305649321597894688782) (lf 57349)) (node (lf 303139) (lf 963886881576763476) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9371729702649489375262) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1130537656418992142) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 3260771) (lf 127556503011396) (lf 1122313)) (node (lf 11068532865973856059404) (lf 8264852992934283558928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 7822284272944942678060) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 2056280) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 86871619690526) (lf 134152230699096) (lf 96217938911367)) (node (lf 29140480991253) (lf 94568200896552) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 105565330604086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975162455) (lf 1098986071620747332) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 864785690951942188) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 864776894657396764) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130485978969063432) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 127552476479496) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335435) (lf 3440961) (lf 135249863294996) (lf 1335435)) (node (lf 125906229502117) (lf 1135024762163740739) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 9371846796239801221150) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3228021) (lf 15570108504) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 8264925050528321617936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832672909) (lf 139649520484396) (lf 14832672909) (lf 14832672909)) (node (lf 8523735087) (lf 1130494776941264932) (lf 8523735087) (lf 8523735087))) (node (node (lf 97316511015049) (lf 1597592) (lf 140750776631366) (lf 97316511015049)) (node (lf 134702322458773) (lf 11543969836) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 7822320312737077985344) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 140750777180230) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 878301994975412276) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 9371729701549977747484) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 936845488643768328) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 91270471270436) (lf 9463472261)) (node (lf 127005338427527) (lf 17047249022) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453701) (lf 11543085096) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 891797948437413910) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 3383707) (lf 9002758795676143108132) (lf 24740957921293)) (node (lf 97318524477583) (lf 9371810759746200797200) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407054918) (lf 9371846805035894243374) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9224480056519836713138) (lf 891803996086911014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 963870386016665654) (lf 16577388695) (lf 16577388695)) (node (lf 1108007568553853078) (lf 9372081002112122585152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 138005219033176) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 900819985864613942) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 105563585773596) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 96767426265100) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 1044909887320686600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3342681) (lf 130853024677926) (lf 1543626759)) (node (lf 7181033515) (lf 5829873768000938803216) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 16912449576) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760168) (lf 1441819) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11610988677) (lf 819744752043212816) (lf 1044926379995103270) (lf 11610988677)) (node (lf 106114751766673) (lf 864776900563173404) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 7896071253637961613364) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 138002669371472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670547) (lf 1008913529518686238) (lf 117108525670547) (lf 117108525670547)) (node (lf 499739) (lf 1144030863786229844) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 9371954913417183887446) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1130538762373087342) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 12886237248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 747682759824424974) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227941) (lf 7674593209172499939340) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 1044931880103510030) (lf 548883)) (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9371756724247253647390) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 698140415546802196) (lf 1990851) (lf 1990851))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 114362497499206) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 819734300642836496) (lf 130303739125925) (lf 130303739125925)) (node (lf 876619) (lf 9371810775139363586092) (lf 876619) (lf 876619)) (node (lf 16980484331) (lf 15838961772) (lf 16980484331) (lf 16980484331))) (node (node (lf 783713206245908618) (lf 98966247596084) (lf 140753461706862) (lf 783713206245908618)) (node (lf 11363464594523139899412) (lf 109961363914792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974726248130400518164) (lf 7896161326730020814902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798700558169410289718) (lf 140754334285892) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256777044238822162438) (lf 1008900880973979692) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1400987) (lf 6715389547731715719196) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 738675560167014408) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 738665111585325064) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 140747421188116) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1144031966183538774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839069255) (lf 9371900839435329765406) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 1130531059751780372) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3252619) (lf 2097240) (lf 1138699)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 1062963874826322060) (lf 8264961095818015064110) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 139654017663206) (lf 1130512369127571492) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114908697043081) (lf 711654507528044572) (lf 8781713142954398154832) (lf 114908697043081)) (node (lf 65425170161703) (lf 954858788715397166) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 9371846814931498893376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1130531063778312272) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145159) (lf 954870335466537012) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 98966515908636) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 1130537656016338952) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 7305793433487435923464) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 11006574628) (lf 10000375941)) (node (lf 1035927981061849222) (lf 83572547715088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 900818886352863272) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 1130533258909286422) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 3506559) (lf 1044925280483475492) (lf 9731940491)) (node (lf 96218744414351) (lf 9371900831738748370960) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407022094) (lf 117659421818926) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727329300565) (lf 137999850078246) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161436819) (lf 1144000075715338268) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 900825488791502912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 123158724870216) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1130533264412213352) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 7896161312436369653788) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1044920335097200652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 1153049057083326472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 13288996934) (lf 4765048839)) (node (lf 15772000427) (lf 6715317483540607893520) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 6715425585324827770924) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353596925313064) (lf 13153894427) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 25840603766799) (lf 954842291477438480) (lf 1153049059096592422) (lf 25840603766799)) (node (lf 864788446912544912) (lf 10470227996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 9371810779537410097204) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 138005085290612) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525703317) (lf 1134993975838007326) (lf 117108525703317) (lf 117108525703317)) (node (lf 516123) (lf 15033630816) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 139653010145376) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 6051207670890045292552) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960965571011592206) (lf 1144019866924638272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028284) (lf 1134993975837786142) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 882790748645785614) (lf 843843) (lf 843843)) (node (lf 3260711) (lf 82472901722126) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1153051256509267982) (lf 1204357)) (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9297978755151535980574) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 16845537300) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152083120300036) (lf 3342697) (lf 130855172161606) (lf 9740205152083120300036)) (node (lf 130304007577765) (lf 7379472327789397770256) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906463941) (lf 116559775957036) (lf 15906463941) (lf 15906463941)) (node (lf 139104127590573) (lf 16509747227) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 109962102767688) (lf 936856480538820676) (lf 9346855575561)) (node (lf 12148170901) (lf 1245224) (lf 12148170901) (lf 12148170901)) (node (lf 1098999269653364932) (lf 8265105215404137693238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783975) (lf 1044943975603830854) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421443301511) (lf 954858784151855150) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 138000521560072) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 792724803009429512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 10067050518) (lf 2483101701)) (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 9371909846634584522782) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 1130537656821645332) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3219847) (lf 17181802604) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 7822239221555506102288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436432455) (lf 7379562416274619760686) (lf 5436432455) (lf 5436432455)) (node (lf 139654017630382) (lf 1130534359360454692) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 936828446616682632) (lf 864780749122306076) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512784544503578646) (lf 900818891721736244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 9371900858127027437632) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 127553751547992) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026202252887867526) (lf 1008905279020490804) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 7379517370382741323804) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 140754333794312) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 9076680864566774104072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 17181212708) (lf 13221666949)) (node (lf 57727112241161) (lf 819738704729260048) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1144019866924613672) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1130537656955863062) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 89620399390736) (lf 1153049058962374692) (lf 86321394720901)) (node (lf 8781505959783715651750) (lf 138548129792016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 138550143057966) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798452) (lf 1071947981182058534) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004465157) (lf 819741998096760862) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581239) (lf 1135012669415194688) (lf 1581239) (lf 1581239)) (node (lf 1549291054346960968) (lf 8265105231896812109908) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852565098911132447113276) (lf 1108013062084804712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478020865789331144716) (lf 1144021519950659638) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 8265105201110486532124) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 1098963530625744908) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 1152999579327774732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 15839133804) (lf 13355786375)) (node (lf 1417261) (lf 85771570872336) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 98967589650476) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 9663963152) (lf 107763951403076) (lf 2080497671)) (node (lf 3691421747) (lf 783713206781984798) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8265105214304626065460) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1130517868833275972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136348821) (lf 109962102112296) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 6641539521041959993372) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 138004682096667) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 8559964864919107715080) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014031999119) (lf 13422362659) (lf 105014031999119) (lf 105014031999119)) (node (lf 21475369022) (lf 7822194193255813709854) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 1130517865209397262) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 107761669537806) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 114359142055956) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 8265006123018195828766) (lf 14295834821) (lf 14295834821)) (node (lf 7315693605) (lf 96767426330644) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499205) (lf 3162479) (lf 127557308317776) (lf 110510650499205)) (node (lf 130304812884133) (lf 9371720687753653223440) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027366541) (lf 9298122878036193493036) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 2097307) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250851340) (lf 117657945423939) (lf 1153049061109858372) (lf 1225023080250851340)) (node (lf 12685058197) (lf 864785696656195628) (lf 12685058197) (lf 12685058197)) (node (lf 9003002017000365523092) (lf 123157516910646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 1130534361642156102) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879239) (lf 11677491246) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 7379481341585722294300) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 9076545756577952743432) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 8560036930209727168534) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 16912449603) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 138549069316126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 738675561106538518) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 17181868148) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 7379562399781945344016) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449747471) (lf 105564793733166) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 96768163627035) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248239752) (lf 954870333855924252) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819292327) (lf 1144013271600185396) (lf 12819292327) (lf 12819292327)) (node (lf 1108007568553951430) (lf 9298167925027583557696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 130852286480472) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10268893333) (lf 12080144436) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808193998979228) (lf 9371765730346996776988) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114603743) (lf 10403020812) (lf 17114603743) (lf 17114603743)) (node (lf 3178773) (lf 8560181037701221892104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 114360350015526) (lf 1006706695)) (node (lf 1400875) (lf 963853892805378064) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1144024264971190312) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 11007123492) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537279629) (lf 711647910458277904) (lf 1098975077242667046) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 774704908015599644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206673) (lf 100067638165556) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 140754334040102) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 963857187447529502) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482905) (lf 1144024266716463176) (lf 1482905) (lf 1482905)) (node (lf 1007709) (lf 138552693194836) (lf 1007709) (lf 1007709)) (node (lf 9445872513900345131196) (lf 1130537662727225452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846763051944411276) (lf 963875879145463872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 123155772080156) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 698139315632504846) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 9395961868) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 2097328) (lf 11208417415)) (node (lf 59927477723173) (lf 6715326490739862650896) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 7822239236948668891180) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 16846028880) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 1134986279256612880) (lf 140750777352262) (lf 87420906365063)) (node (lf 12282388627) (lf 954849992622374942) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 138550545711156) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298262528114529304756) (lf 1130531062973005892) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957885309074) (lf 783720904101576748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056381) (lf 86871887822876) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130481580922486792) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 107761266884616) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999903581552459926) (lf 1135017065582231619) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559217) (lf 7084333437505344225310) (lf 12953559217) (lf 12953559217)) (node (lf 1876131) (lf 1130531059349127182) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 127552879132686) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 1153011674090078222) (lf 548869)) (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7084360459103108497438) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1107970730014720014) (lf 1990891) (lf 1990891))) (node (node (lf 22541129293831) (lf 3309923) (lf 134153572876356) (lf 22541129293831)) (node (lf 97318390292645) (lf 86871082516496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234301610) (lf 15570108443) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6420178585566483398790) (lf 10939990056) (lf 135251742343256) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 95667712540712) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 9298023804341949300790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 1130537660042870852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327059) (lf 900814488306475052) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 10469310492) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 9127026696) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 135249057988616) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3473729) (lf 17181081620) (lf 1597579)) (node (lf 125905692565637) (lf 1135024766928781398) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 7896161313535881281566) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 85222083985428) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 3277173) (lf 15972810840) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 95667175669776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906414733) (lf 98967723868206) (lf 15906414733) (lf 15906414733)) (node (lf 13503584176538450182190) (lf 138000521789476) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114908697059465) (lf 138548666662979) (lf 1153056757825585222) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 1135001674298916908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 7896107289032050409536) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 140754334302278) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 864790088998453300) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 6715425576528734748700) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1130533257969762312) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 96766150770696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 11812503588) (lf 10000343173)) (node (lf 819750800901554310) (lf 1144052852273938499) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 1144008871808172072) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 85222218203158) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 1153012775078117412) (lf 9887652990688889487364)) (node (lf 131403519221927) (lf 109960827043856) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322848423588385046542) (lf 7896161322331974303790) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007157) (lf 1130512369261789222) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 12215058486) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 7896161336625625464904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 17180590107) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 954870335600754742) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 9298023790048298139676) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 882790748511567884) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326231) (lf 140746615881736) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 135251071254566) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 6346382602065745772560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 6641611587432091074604) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282128667113555558440) (lf 1441947) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11611119757) (lf 864770297789153296) (lf 140748629147686) (lf 11611119757)) (node (lf 864788446912544912) (lf 900805697582202908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102158438002440724053245970) (lf 8265006135112823734324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706483601589) (lf 11812429912) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 10940039198) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 14362542166) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 138552827412566) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 140754334679156) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 864777994169024542) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1130494775464869902) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 8781587004781436207116) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1071953477867782158) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 7822239229252087496734) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1130485979774369812) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 13288276038) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 900799095143464976) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 109962706092076) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 15973179502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206245908614) (lf 100065759223862) (lf 140753998577782) (lf 783713206245908614)) (node (lf 11363716799950764785700) (lf 116558433779752) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 117112149942421) (lf 116560447045686) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 1130517868967493702) (lf 17114783987) (lf 17114783987))) (node (node (lf 87421443301523) (lf 11544059948) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 7084324429206577840156) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1130493675550572552) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 9002749773083725561864) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1089541) (lf 3178821) (lf 91269531746326) (lf 1089541)) (node (lf 1026919682161262724) (lf 15033172003) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 8265105202209998159902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1130533258775068692) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3277175) (lf 135255500439656) (lf 1006739467)) (node (lf 61026049810471) (lf 7379508356586416799760) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298791052) (lf 100067235512366) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1144045712696983726) (lf 90170356072484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114910844559501) (lf 783715955829489692) (lf 1153052362329145452) (lf 114910844559501)) (node (lf 65424633159703) (lf 11678187566) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 7896161332227578953792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001705) (lf 1130533262801600592) (lf 17249001705) (lf 17249001705))) (node (node (lf 6715326495144419672198) (lf 963869282075697204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980123837) (lf 9297969746852769595420) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1107970729612066824) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 7674728314962298044424) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 127554355527716) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 774702708455473168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 12080021544) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1071941933532561430) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3539327) (lf 140748494929956) (lf 95118293049483)) (node (lf 131403384971407) (lf 117657408552976) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 1044926383417786406) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7748434236364146507923) (lf 1144021518205829148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953510069) (lf 954868684320047168) (lf 12953510069) (lf 12953510069)) (node (lf 53332287332425) (lf 138551887888456) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 1071984265065775208) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 116558702215196) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1130531059214909452) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473693) (lf 1153052355618258952) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 13960085584) (lf 9597689991)) (node (lf 11745452171) (lf 7084252365015470014480) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 7084360466799689891884) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 13154607172) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080514063) (lf 963859940119330832) (lf 1153052357631524902) (lf 2080514063)) (node (lf 105564995960976) (lf 1134992878205894684) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309215443) (lf 109963242962996) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 138005219508342) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 1144003926154002462) (lf 117108257235077) (lf 117108257235077)) (node (lf 1007679) (lf 16912679036) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 139654889193596) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 6124994647185017716744) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399830) (lf 954873077803057219) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 6641602572536254922782) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 1130511268139532302) (lf 942187) (lf 942187)) (node (lf 3457321) (lf 90169483231246) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 11812372500) (lf 1335429)) (node (lf 29140078370853) (lf 1144030862041055299) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910847266882) (lf 9371765731446508404766) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047258181) (lf 738675560972320788) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 3195245) (lf 135253218738246) (lf 84122371432583)) (node (lf 103915728511117) (lf 7822194185559232315408) (lf 103915728511117) (lf 103915728511117)) (node (lf 13624713357) (lf 9298113870836938735660) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 16510050422) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898509) (lf 109961363914819) (lf 8560226106682844512324) (lf 44531361898509)) (node (lf 16443154611) (lf 139648178307112) (lf 16443154611) (lf 16443154611)) (node (lf 990909030104334484) (lf 117659958689846) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 1130531063107223622) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985504407) (lf 1008901984982138926) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 9371720694350722990108) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 882790748243132424) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 7674593206973476683784) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 135249997512726) (lf 4630585349)) (node (lf 30239724199943) (lf 1135030259721961539) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023044231) (lf 123155906297886) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041038983332) (lf 1107970730417373204) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3375485) (lf 135255903092846) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 100065222246416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747531) (lf 7822284274044454305838) (lf 7449747531) (lf 7449747531)) (node (lf 7986913395) (lf 1130537657895387172) (lf 7986913395) (lf 7986913395))) (node (node (lf 7674638247921714299016) (lf 900805692213452828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730988573316399126) (lf 954862087250280500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105589) (lf 138004279394392) (lf 2105589) (lf 2105589))) (node (node (lf 7896026205551489900678) (lf 1008913530995081268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 7822239228152575868956) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 698136016963354636) (lf 778271) (lf 778271)) (node (lf 3178765) (lf 1153029265873731592) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 11812519974) (lf 13221798021)) (node (lf 57727112224777) (lf 864774701003046928) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 954873077803057192) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1107970730551590934) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 83572547936272) (lf 1153052357497307172) (lf 95117487743109)) (node (lf 8781442908838841073806) (lf 139647641436176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 139649654702126) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781667380) (lf 1130534359494672422) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 46732801187861) (lf 864777994370547742) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499289) (lf 1144019868669952064) (lf 1499289) (lf 1499289)) (node (lf 778333) (lf 117661971955796) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 1130538761970434152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 900825483422752832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 117658213859356) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 1130537656284774412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408159) (lf 90169349013516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 15973351534) (lf 10134610055)) (node (lf 24741897609229) (lf 9297861653864642740240) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 9297969755648862617644) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 13288562758) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154370575) (lf 10939924496) (lf 1044942877501489220) (lf 3154370575)) (node (lf 12282405043) (lf 810734804546256926) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 117659824472116) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 107762542116932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 109955995164712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 7084261378811794538524) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 698134917183275016) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 90169080578056) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122606218043535) (lf 13423108168) (lf 122606218043535) (lf 122606218043535)) (node (lf 21475369020) (lf 94568603549726) (lf 21475369020) (lf 21475369020)) (node (lf 1925349) (lf 85221681332238) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 108861181181966) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 9932832788) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 14362632278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 105563719991326) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 138000521658388) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3285391) (lf 130855843250256) (lf 110511187370117)) (node (lf 130303739076749) (lf 7084333429808762830864) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611409) (lf 123156845821996) (lf 15906611409) (lf 15906611409)) (node (lf 8523735147) (lf 2097275) (lf 8523735147) (lf 8523735147))) (node (node (lf 1225023080250851336) (lf 1245219) (lf 936857580050448454) (lf 1225023080250851336)) (node (lf 12148056213) (lf 900814493675225132) (lf 12148056213) (lf 12148056213)) (node (lf 1098999269653250196) (lf 138550679928886) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 1130537660177088582) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 1135002771930857507) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 7895990175650529263644) (lf 4094074925) (lf 4094074925)) (node (lf 2072797) (lf 85221278679048) (lf 2072797) (lf 2072797)) (node (lf 3318163) (lf 1153012773199069192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 936845489583292438) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 16913031292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 139648580960286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 138000521674774) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3506557) (lf 17181884534) (lf 1155085)) (node (lf 97318524510351) (lf 7822284257551779889168) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449698375) (lf 9298023799943902789678) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 138000521805862) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 963856087935901724) (lf 1204243) (lf 1204243)) (node (lf 12819292311) (lf 864791194214334518) (lf 12819292311) (lf 12819292311)) (node (lf 999917328870719638) (lf 9371954901322555981888) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 138004682096728) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 1135006070465912884) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 7379562406379015110684) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 16845471756) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 936823495189987336) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 11140792358) (lf 1543577607)) (node (lf 3154485291) (lf 10201726992) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 14227767336) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 16845668388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611021453) (lf 878288798419763216) (lf 1107982276497424422) (lf 11611021453)) (node (lf 106114751783085) (lf 783712107270357020) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 9297978767246163886132) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 138001864065092) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190675) (lf 963857187447791646) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581209) (lf 963886878691082324) (lf 1581209) (lf 1581209)) (node (lf 761883) (lf 139652204838996) (lf 761883) (lf 761883)) (node (lf 9445872513900345000124) (lf 1099009161364930670) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990878240020267148) (lf 1008911880586788928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 9298167905236374257692) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 698140415144149006) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522847) (lf 129751768203276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 108864805060676) (lf 13355901063)) (node (lf 59926403915789) (lf 7084261372214724771856) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 7896026213243641315372) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 720923) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 1143993478645571600) (lf 114361021169744) (lf 96216999387271)) (node (lf 16308953267) (lf 10604445726) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 139650057355316) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 810742495423397932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 698139315229851656) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 108860778528776) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 999903581552459918) (lf 1144024264971190339) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728433) (lf 7895990176750040891422) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925351) (lf 1071941932995690510) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 130851414065166) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286727) (lf 3424565) (lf 792724803412082702) (lf 286727)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 614467) (lf 98966650126366) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130538755930636302) (lf 1925315) (lf 1925315))) (node (node (lf 40133315338247) (lf 3342691) (lf 135253084520516) (lf 40133315338247)) (node (lf 97318390292621) (lf 9297870661063897497616) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249731208) (lf 105564659515436) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 15570526312) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 94568939978796) (lf 17181311064) (lf 711647915559436422)) (node (lf 64324987412501) (lf 100065759117352) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974708232082422267924) (lf 9371810780636921724982) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13798732086116386390102) (lf 1107993270875504708) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 30238650327047) (lf 954857684640227372) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466523) (lf 1144000075715117084) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 10402988040) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 17180983304) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1153011674492731412) (lf 1335443)) (node (lf 810742502000967812) (lf 1144031961552699427) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 116558836432926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 137998642118676) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609030) (lf 3309941) (lf 16375513176) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 9371729694952907980816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298791108) (lf 7822239238048180518958) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 140203773485231) (lf 882795697320525860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114910844559503) (lf 139648178307139) (lf 1044949469739286608) (lf 114910844559503)) (node (lf 1499191) (lf 1144008873553674284) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 109964048269376) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249001717) (lf 138002668650576) (lf 17249001717) (lf 17249001717))) (node (node (lf 118208171532423) (lf 900818886352986164) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107741) (lf 7822230220953321111580) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 1130534357481406472) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 1044931879700856840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 108862657576996) (lf 11074084997)) (node (lf 1035927981531652258) (lf 702645114417414160) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 900815587817930792) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 137998776336406) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3441023) (lf 1044931881579905060) (lf 86321394720907)) (node (lf 105015240155279) (lf 9371846788543219826704) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182422974478) (lf 116559910174766) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68727329415253) (lf 1130517866820010022) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1135007171857055798) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 116561655005256) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 17180876888) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 1008913531129298998) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 9371810766343270563868) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 85221547114508) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 9003056017858387312648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 17181229094) (lf 2617434119)) (node (lf 11745468587) (lf 6420169578360718196752) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 95669054717996) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 1441915) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6346382602072256233604) (lf 900799095143686160) (lf 9003056034351061729318) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 954848893110747164) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 105565196386356) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 16845766744) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 10603749406) (lf 86321931657349) (lf 86321931657349)) (node (lf 516147) (lf 1135024764043100246) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 139652339056726) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 78074452492296) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 34636696838159) (lf 13087801408) (lf 34636696838159) (lf 34636696838159)) (node (lf 9371810785588483047582) (lf 900806791724859422) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 96767426281486) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 1153052355886694412) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 140749300678670) (lf 1106053)) (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 8264961087021922041886) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 9932333076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152082650513412) (lf 3260777) (lf 127556637229126) (lf 9740205152082650513412)) (node (lf 103915728511141) (lf 9664004112) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 7896161321232462676012) (lf 1663115) (lf 1663115)) (node (lf 15906726061) (lf 16846274670) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206178758790) (lf 107214598766646) (lf 891820484265033796) (lf 783713206178758790)) (node (lf 11363716799950764785684) (lf 117657945423912) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 121510330671253) (lf 9298113876334496874550) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 108862053744710) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615582834835) (lf 1135001672419401772) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056347) (lf 7895981168451274506268) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 747682759421771784) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 9076536749378697986056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3195205) (lf 11812388886) (lf 872488965)) (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 117658348077086) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1071941933398343700) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3449251) (lf 17181769832) (lf 2885787659)) (node (lf 61026049810447) (lf 98965710602256) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970471896088716) (lf 9297978763947629002798) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 131407344877742) (lf 1044925283906158628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114910844559497) (lf 819744752848519196) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437260579116744491030) (lf 1144009973065302062) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151126) (lf 116561118134336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105591) (lf 1130534362313244752) (lf 2105591) (lf 2105591))) (node (node (lf 7895918115861830975622) (lf 963877534721294388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 9371756723147742019612) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1130538755527983112) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 882780299661443080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 130852890460196) (lf 13221601413)) (node (lf 22542605918217) (lf 783709907710230544) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 864791188308672552) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1130534358420930582) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 1597475) (lf 9003056033251550101540) (lf 10537246859)) (node (lf 131403384938639) (lf 123154966773776) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 123156980039726) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 1499317) (lf 963875883574804544) (lf 1499317) (lf 1499317)) (node (lf 1549287205854937160) (lf 139651399532616) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 14020088513050675216444) (lf 1130534363923857512) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269899) (lf 1135007169977540662) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 9298113862040845713436) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1071941932861472780) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 5460875833932270125068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 1441880) (lf 10134560903)) (node (lf 15772016811) (lf 7379400270195359711248) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 7896017206044386557996) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 16845930564) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 891820490170613828) (lf 3154255887)) (node (lf 105564995944592) (lf 1144000077460652060) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 116560312827956) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 17181925552) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 1144001175226966046) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 17046896766) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 137997836312584) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 7231799291609604079624) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399822) (lf 954873085252239432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 6715389548831227346974) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 891797947900542990) (lf 942147) (lf 942147)) (node (lf 3244331) (lf 91268994875406) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 107762072190996) (lf 1597573)) (node (lf 29140078338053) (lf 1144030866671910996) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940559313576148996) (lf 7822284265248361283614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 747682760227078164) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3244397) (lf 17181491270) (lf 110510650499207)) (node (lf 130304812916909) (lf 94567664025616) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832771269) (lf 9371900847131911159852) (lf 14832771269) (lf 14832771269)) (node (lf 16980484269) (lf 16509788278) (lf 16980484269) (lf 16980484269))) (node (node (lf 44531361898505) (lf 116558433779779) (lf 1153035866970128452) (lf 44531361898505)) (node (lf 134702322573461) (lf 810742501127651372) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 9298122883533751631926) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 1130533262130511942) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171548823) (lf 1008913530592428078) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 6715398554930970476572) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 1130511267736879112) (lf 1810645) (lf 1810645)) (node (lf 3260675) (lf 747672310840082440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 6125057705276382412822) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 1144037461594194016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575462789314) (lf 9298167906335885885470) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 10403102742) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3391869) (lf 17181818990) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 9297978747454954586128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449747527) (lf 7896071250339426730030) (lf 7449747527) (lf 7449747527)) (node (lf 7986896979) (lf 1130538757407031332) (lf 7986896979) (lf 7986896979))) (node (node (lf 936845489248256140) (lf 900827138327379996) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282388647) (lf 12080840756) (lf 12282388647) (lf 12282388647)) (node (lf 135804653068487) (lf 117660629778496) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007273) (lf 138004547862616) (lf 2007273) (lf 2007273))) (node (node (lf 7896026205551422750854) (lf 12080021539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 100066027552796) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 1130481581190922252) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 7674737322161552801800) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 107763280150566) (lf 7231862348606289805445)) (node (lf 1333088032240467976) (lf 900803498022076432) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933703852101) (lf 13422362664) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1130538756467507222) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940485) (lf 734172510832263184) (lf 96768164036646) (lf 9731940485)) (node (lf 8781505959783715651726) (lf 9372080975723843518480) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206729) (lf 9372080992216517935150) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 1130537658029604902) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10182981046450943836164) (lf 900806791725080606) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953493657) (lf 954873082366558280) (lf 12953493657) (lf 12953493657)) (node (lf 761939) (lf 9371909876321398472788) (lf 761939) (lf 761939)) (node (lf 141304224653501) (lf 140754334580840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164998020038606860) (lf 954868679756480547) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 9298122869240100470812) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 1107970729880502284) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440927) (lf 11812306956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 16376004724) (lf 11208351879)) (node (lf 59926403964965) (lf 9371648630159615164432) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 9371756731943835041836) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 16845946950) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 9664225296) (lf 936857585956028486) (lf 87420906365067)) (node (lf 12148170899) (lf 819742003801014302) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 123157382692916) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 138001863344196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641530511650192507012) (lf 1335336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 7822131141761518780444) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130480481410842632) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 91268592222216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771350710796430) (lf 13422362691) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575601) (lf 9297933719155262193694) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 137998239465486) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 114358739402766) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 127553281785876) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 14362001475) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495621) (lf 9371810767442782191646) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 882790749048438804) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3482023) (lf 135253889826896) (lf 110511187435657)) (node (lf 6936768500368374268044) (lf 7379481334988652527632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906513037) (lf 9298167914032467279916) (lf 15906513037) (lf 15906513037)) (node (lf 69826438324271) (lf 2097403) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 79724190736521) (lf 1335448) (lf 8560226107782356140102) (lf 79724190736521)) (node (lf 16443154597) (lf 954857689203769388) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 139650191573046) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 1107994370387132486) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488019) (lf 1135002771931029550) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 95667980976156) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 137997836812296) (lf 1810589) (lf 1810589)) (node (lf 3326211) (lf 882802293115224072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 140749300744214) (lf 4630683653)) (node (lf 100617059360903) (lf 17046986878) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 9372080983420424912926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 882790749182656534) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3539325) (lf 792724804888477732) (lf 15944059559947)) (node (lf 131403519221931) (lf 105562780467216) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449698319) (lf 9371810776238875213870) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 882796796832153638) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 12282290327) (lf 900819991233364022) (lf 12282290327) (lf 12282290327)) (node (lf 1108007568553951382) (lf 138551351017536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 134150821412952) (lf 1024123) (lf 1024123))) (node (node (lf 10268876937) (lf 1144013269854871604) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 7822284264148849655836) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 738675560435449868) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 8560226073697495678984) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 127554489745446) (lf 2617319431)) (node (lf 3020251147) (lf 1134990678645768208) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 14362001448) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 11141341222) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 810737552788455440) (lf 8560226090190170095654) (lf 95118293049477)) (node (lf 97318524526737) (lf 810733705034629148) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329702032) (lf 9371765743541136310324) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 108863463579718) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 1008895937332641822) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565331554456) (lf 14228324436) (lf 105565331554456) (lf 105565331554456)) (node (lf 680011) (lf 9372081013107238862932) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 1130537662861443182) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 1008911876090257472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 138548935098396) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 10403037198) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 135249326424076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 114362363281476) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 7379409277394614468624) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747652) (lf 100067101294636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 1269848) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 89620667891740) (lf 1044949474571255888) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 1134993977717522462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 7379562420672666271798) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 1071964473856475204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 819749701120606252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 774704900767809564) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130484879457419272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 114358336749576) (lf 17249067233) (lf 17249067233))) (node (node (lf 8191210140077751713934) (lf 963886874261880867) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559281) (lf 8264925058224903012382) (lf 17248559281) (lf 17248559281)) (node (lf 1990887) (lf 1130534357884059662) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 135249460641806) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548871) (lf 3522869) (lf 96766553423886) (lf 548871)) (node (lf 417827) (lf 14227767331) (lf 417827) (lf 417827)) (node (lf 680003) (lf 9297969747952281223198) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 140747891392526) (lf 1925283) (lf 1925283))) (node (node (lf 40134926016521) (lf 3178857) (lf 17181474884) (lf 40134926016521)) (node (lf 130304007577771) (lf 9371657637358869921808) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933164) (lf 16846225512) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 783705509597364358) (lf 98966247473187) (lf 140753059053672) (lf 783705509597364358)) (node (lf 64324987297813) (lf 105563317338152) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 109963377180726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390070) (lf 1130538759554515012) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447049751) (lf 963864884028997667) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 6641602571436743295004) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 16845438984) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 792723703497785352) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597587) (lf 3522881) (lf 96766956077076) (lf 1597587)) (node (lf 1026919682631049378) (lf 1144031961552699459) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 9298113863140357341214) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1044920335634071572) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803498022609028) (lf 3211639) (lf 16509747288) (lf 900803498022609028)) (node (lf 8707709976289488437388) (lf 6715425569931664982032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990906280788394124) (lf 7896026214343152943150) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 140203773452463) (lf 891802896575283236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97316510998665) (lf 734173611149213724) (lf 1153049061915164752) (lf 97316510998665)) (node (lf 65424633258007) (lf 819750799894036526) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9298059838636526469184) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 1044949473161969744) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782210711) (lf 954862082686738484) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 8264952078723155656732) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1098963530357309448) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 140749300629512) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 114360215797796) (lf 13221568645)) (node (lf 1035923583015338118) (lf 711652313672171536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 11677319208) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1044920335768289302) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3473791) (lf 140749300858916) (lf 95117487743115)) (node (lf 131403519221903) (lf 116557896908816) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054862) (lf 9371900848231422787630) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329415221) (lf 91269867700262) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1144014371111813174) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 117661166649416) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 17181925464) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 109961632350236) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 137998105247756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 9076842994153359736840) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 13154779204) (lf 4764917767)) (node (lf 11611234443) (lf 6641530507245635469328) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 9371729710346070769708) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059530792) (lf 2056368) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1171471) (lf 954852740864573456) (lf 9076843010646034153510) (lf 1171471)) (node (lf 97318457409680) (lf 963856092365504540) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309199059) (lf 9298023803242437673012) (lf 16309199059) (lf 16309199059)) (node (lf 16980549845) (lf 138004279984232) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 13087522846) (lf 99516339658901) (lf 99516339658901)) (node (lf 516139) (lf 1144031963297857622) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 138553498501216) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 792711608869699592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551816850382935736334) (lf 1135012667535679552) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 10603528222) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 138000521609230) (lf 827459) (lf 827459)) (node (lf 3211559) (lf 81373390077966) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 8707800029585975410702) (lf 1138821)) (node (lf 1466531) (lf 1135023662652096579) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 100066161770526) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 10403086356) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152083120300038) (lf 3309929) (lf 129755660517446) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 1143993478645350416) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415749) (lf 8265096202707324796972) (lf 14027415749) (lf 14027415749)) (node (lf 16980484325) (lf 16375570548) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 105563317362752) (lf 8560181070686570725444) (lf 1187857)) (node (lf 12148170917) (lf 123155503644712) (lf 12148170917) (lf 12148170917)) (node (lf 134704470204565) (lf 9371900852629469298742) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 138001997561926) (lf 16577880247) (lf 16577880247))) (node (node (lf 118207768879251) (lf 864786790463569966) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 94568469331996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843421) (lf 1130494775062216712) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 1153011673687425032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 108861718052886) (lf 1409359877)) (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 9298122870339612098590) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1098963531162615828) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3187075) (lf 135255768875116) (lf 9597722763)) (node (lf 61026049777679) (lf 9371756716550672252944) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298741900) (lf 9371765740242601426990) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139654017663150) (lf 1071946881670430756) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 792713258540826760) (lf 878301993364799516) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512784544503578662) (lf 864790094702706740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 9298113881832055013440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023657) (lf 1130537660848177232) (lf 2023657) (lf 2023657))) (node (node (lf 7896026205551489900690) (lf 1008905283517022260) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 7084369465202851627036) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 140747891343368) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 8560172030501967134728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 135250937036836) (lf 11074183301)) (node (lf 57727112241189) (lf 810731505474502672) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 12885426216) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 1098963531296833558) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 1335363) (lf 9076843009546522525732) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 9298167898639304491024) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 9371954891426951331886) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781798484) (lf 1130533259983028262) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29139004465171) (lf 810734798842003486) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953510041) (lf 12886147136) (lf 12953510041) (lf 12953510041)) (node (lf 1549291054346977352) (lf 9372081006510169096264) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14020088513050138345532) (lf 1130537662458789992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286173) (lf 1144014369366499382) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 9371900838335818137628) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 1130534357749841932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 7674485122781442850828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 15570698344) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 7822122127965194256400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 13288128539) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080497675) (lf 1008885487811190800) (lf 936856486444400708) (lf 2080497675)) (node (lf 1466419) (lf 774706007527227422) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 9371900851529957670964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 1130512371275055172) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670533) (lf 1144021518340046878) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 1144052854018785404) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 16845766683) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 675614716802023432) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572064459407374) (lf 963880277192015939) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 7379472335485979164702) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 11812323342) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 108861583835156) (lf 1138823)) (node (lf 55528894341157) (lf 1008923970718318627) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 7896071241543333707806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1130494775867523092) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 3260781) (lf 13959364688) (lf 84122371432581)) (node (lf 130304007577741) (lf 9297933711458680799248) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906513093) (lf 117659287601196) (lf 15906513093) (lf 15906513093)) (node (lf 1135037413930598572) (lf 16846340214) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 117658684162134) (lf 1044942872669519940) (lf 44531361882121)) (node (lf 12685058213) (lf 819749700382408748) (lf 12685058213) (lf 12685058213)) (node (lf 1098995421161226388) (lf 9371909859828724056118) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 1071965573368102982) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834823) (lf 11678277678) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 7084333436405832597532) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 1130512367248523272) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 9002758780282980319240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 8560027923010472411158) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 16912769148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 9371954882630858309662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 16845553686) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3416479) (lf 135256305746036) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 9371765723749927010320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436399631) (lf 8265006131814288850990) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 140754334023716) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248256136) (lf 954848888547205148) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282388631) (lf 1135006072345428020) (lf 12282388631) (lf 12282388631)) (node (lf 135804116066455) (lf 123158187999296) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105577) (lf 130849266401307) (lf 2105577) (lf 2105577))) (node (node (lf 84122774184073) (lf 12080930868) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 9297978754052024352796) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431)) (node (lf 3457297) (lf 891787498916200456) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3473751) (lf 108862791794726) (lf 1105927)) (node (lf 1333122667058069512) (lf 954846693550620688) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874309) (lf 1135017065582231592) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 11006148635) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 702640711203520528) (lf 1044931881714122790) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 85772107841564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 7084369478396991160372) (lf 14027399313) (lf 14027399313)) (node (lf 13724936101521842143284) (lf 1130538757541249062) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10182981059645083369476) (lf 954849988058832926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581237) (lf 13423018056) (lf 1581237) (lf 1581237)) (node (lf 761931) (lf 123159530176596) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 1130534364192292972) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386137229) (lf 954868679756505152) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 9371909845535072895004) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1130538755796418572) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473695) (lf 108861046964236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 16510222454) (lf 13355835527)) (node (lf 59926403964941) (lf 6641539514444890226704) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 7084369473998944649260) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 13959913552) (lf 7449960491) (lf 7449960491))) (node (node (lf 96216999387275) (lf 13087408144) (lf 108863463030854) (lf 96216999387275)) (node (lf 16308936883) (lf 864778000074801182) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 9298167918430513791028) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 1044942876092203076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822122132367603810436) (lf 548904) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548443) (lf 8264852999531353325596) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 698136016694919176) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 11812274184) (lf 17249067261) (lf 17249067261))) (node (node (lf 999886538786652302) (lf 13423370312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744817) (lf 9371720695450234617886) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1044920335231418382) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 9530179598) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 134150351650836) (lf 1204363)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 109961766567966) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549))) (node (node (lf 684626317392527492) (lf 3195253) (lf 17181573200) (lf 684626317392527492)) (node (lf 8707709976289488486564) (lf 7822203192758487072784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906611397) (lf 138550008840236) (lf 15906611397) (lf 15906611397)) (node (lf 8523735143) (lf 747687708499165220) (lf 8523735143) (lf 8523735143))) (node (node (lf 97316511015053) (lf 1245251) (lf 1044943972181147718) (lf 97316511015053)) (node (lf 16443154581) (lf 963864888458526764) (lf 16443154581) (lf 16443154581)) (node (lf 65426915254343) (lf 9372080996614564446262) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323415) (lf 1130538759688732742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 1144009973803499566) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 9297942725255005323292) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 1044920334828765192) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 891809492369981448) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 1153030366324899862) (lf 4630814725)) (node (lf 127005875364007) (lf 17046683715) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 819749693805658152) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1130511268676403222) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 3359103) (lf 747687704002871332) (lf 24740957888523)) (node (lf 105015240155303) (lf 9298023783451228373008) (lf 105015240155303) (lf 105015240155303)) (node (lf 7449665551) (lf 109962840309806) (lf 7449665551) (lf 7449665551)) (node (lf 16309182643) (lf 1130511269750145062) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 16577388711) (lf 954863186761908278) (lf 16577388711) (lf 16577388711)) (node (lf 1108003719927611542) (lf 139650862661696) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 138005084799064) (lf 1040507) (lf 1040507))) (node (node (lf 84122707067016) (lf 1144021519816441908) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 7896071240443822080028) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130494775330652172) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 1153035862943596552) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 129753513033766) (lf 4764803079)) (node (lf 7181017131) (lf 1143997877900525584) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 15033172008) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 16845684774) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10537246853) (lf 810727102260609040) (lf 8707800042780114944038) (lf 10537246853)) (node (lf 106114751783057) (lf 819740904289386524) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 7379562419573154644020) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 138001998282822) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626131) (lf 1008893184392585246) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 1135023664531472468) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 123159664394326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 1108016360619688046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 12885426211) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 139648446742556) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668560) (lf 738675560569667598) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195173) (lf 17181016076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 13154058308) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 7822131135164449013776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 936859236700815496) (lf 9297978762848117375020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1007704) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 85772108062748) (lf 127555160834136) (lf 96217938911371)) (node (lf 1482805) (lf 1144001176972279838) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 7822284278442500816950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975260727) (lf 1130534361507938372) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957885309060) (lf 864785697394393132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564827) (lf 819740897712603164) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 698140414741495816) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 9127526408) (lf 17249067201) (lf 17249067201))) (node (node (lf 1335331) (lf 963886874261880899) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151792) (lf 95668115193886) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 1098963530759962638) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 17181032462) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p33510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47da8ccc6f10dbe1832830c3990b06168c82fc5cd20b70fbc82cc87510ee20920fcc1c903f12cf62dc8b3ca0af099416d82d4a0ab16042a585c6a0571d042cb86e70ebd2cf63a18781114b0f5c3b9488d8f421f5242ec1c30b9613ec0e9475d8b361d7235bc7410eb61d7435b817f8c4e18320bcc179002205fa053c209008a18bc18e822a814b029c00680a48f2f01b40524793803e00642df81048f23002c3c98790868b01ec1a247758e861c2c3b8856b0d81153e2e68767087b22fc4384437800e00048ce4345881614dc32a843c84870f848f6410b8c4a19ba041d1e50f59001602d805d00be01640878083000a3fcc817906920ae015c160820b1cea10dc32b86532122090c1a2810a83e7185410c410b821607cc0c9877516061a84589443780ae0212002c10f00b6017402c80570816001471a8fe9205640b41608659021610f48df85bf07b607e2042c20b240500162058117021e017402c8057000a02148358ff520b2153c32c8797237d02160028083010a043c02e805900ae10dc2a7885d20c219448ed91e108d2415242ec0570cb247f48df885d068e3fe47fe863923c211a48cc8ff08a9f153c7f682c720c1153e16182c11ff510de7f7905320e60b3442e4005822e017402c8057000a41ac7fa905905820cf48df400581060214087805d00b2015c45280050a9e10dc8fe885d1ff1153e8f3905c886f082c32c82c11ff211bc8f791f8800b102c0028083010a043c02e805900ae153c4468fed23b6042c82a8469086e069c0ca8b3c911b043c02b8659236e21768df865908161e5e08581a70879153e452840b01060214087805d00b2015c90091db20b647642348497086e417c28e860f0cd222343cb885d0a9e171426e5203867a0922900c2c10cb2015c8dbd1b723c147be8f78248a36f11a48db8ff0914b017402b90530cb2478423488a520cd47fe1ee876ea3fb082c3268246a3f7165425551f9881611bc325843aa3ef0e641f751f58f2e21742a651f384e20ba28f8c13f036147be0cd8b08a3db1d0c3ba400580b6017402c8057064a47b40028fe9205640b416091bea3db0c9402e805f00b2015c7f9906920ae0b046fdc20b0485001608b8083010a043c02e805900ae102c6fd90591cba3fb472f80050216041c0f980b723b6415423484370a6612542be40059bf6017402b811720b201647f691e720ba414c041808505520b1c83091db23b211a48f084970caa417c0029062a3b7015c8f3905d081647b421e865523b547b602b91e720ba14dc8edd1db20c537ee1928057041646aa452c6590816020c042805723ce10f4837853723b641da44cc4e50af90afe23582be8f7722c43dd487b915e22623cdc79b11491e3e6fe8dfb0af9001631f8007000a183c3388665110e1e3c43d88990bde1bfc35151eb90de20c23efc8b10fbd47a628e854ca3cf11bc15fc64b23c102e60e680b885730afc15c838ea33b15348ce8416a3cb226c42e51e3881610da8f0c40b0871475632c82d0a397102c8ea47a78fb617343d388788fa3472c3e851df8d320b528eec4c30f461f5a8a6c8710b9921068a68840a3b718e48cc51d99fe2419c1609054a3af1d0c12586530cae1dd28eac6590871474e32b8248a3a304fc0d551cf89aa17623e6c5930f9947361d981dc907b20f48e5c8c110e147260b781610051471e0ae816b005107762cc81dca38b165428951c3881610f28e0c40b0cb210f28d2c1c7234946fe1058659049546f62c784d5094d46ee2728518a3730eac1ff51b78c6e46628d1c1c7234546d6460883ca36720bc3dec89b0f7922564548894a363163c25348078f4e201a8d7c7410eb946b6458882ca357196412451a990e221464608850a3231f1c43947a38f4621023fac8b70fe921560e491908f431e8442a51a7838e46428d2c59d23470ea40ef51a1874e45da8cfc54d233b20b4458885aa26b167489a519b900a22b43e451918b3e46423b7c7430edd466600380010c2610548cbc665232b20b44588888a32707240e68104a3230edc0ef518f8cf21a5a8c6c805115a22e28c5c64f0d51462613282d0a30f17f430186a8a30b17c42f986a8a3071e9445d518181761a148bb517f82e6108c28d517d86920e0c16c517b81be077a8bcc20d041e0e3a8bbc265054545d63a083b50d2a1d7a8aac73d22a945ce03580a1001e04128abc3bd22ad45c63d187b7023145be40f87c7916e1f1a8b6d15f07d507ee08081fa828f051c0fc516b903e200e45b8802a2d31034207857c8a5b13842965167829a1b0c28a516585e6458e13283ad071d45860e1858b03a5457e8a1881ea2bb0ebc0b383f2a2b7077c0ed83af02f5456615a836d0661455e1788330a2ab162c3a651538392064c0fc47e58c5a1092358c8af0fc91abe35785fb0d6104260848017021545461f588278f4e209a8a7c78f10f617ba8a5d14b0ecd453644e88c6a297231c3fec89d0ff91fe646087f8a29304fc0145147839207ea8a2c4e50a29450e45b88b4a283207489fc8c10fa144f646487d990ee1f6245fc8c1117d44ee1d6829ea2730fbc89bc8bf1182207289ac1c701c61f361d981de8f4b1e943e651338b4a17320eec1c702d207721f9c1c703b90fc61f9835f07e144c60e18585072e074a897c1c50b520f040f545d1891612922e7c5d10aa6173a896c3bd07e1) (ReplayFast.packedGroup 6 0x1eda402c8ad1009205645b88148fdf22dc3f7484591822112404c8c11011204e44d881290d7226c45547ed91521fb23dac8b10f691e36457878c8bdf22142f74869910617ba433c8810bdd219643f85ee8abf21b42af486390ce157a423c8690abd2116431855e902f21ac2af481590ca157a271c84709c5204e42284e286df205c1b747f1902a0dba3f7c81306dd098e3f782628fdb1fb413147958fe2098a005c79500151e363c6800a8f331e64005479d8f3a002a94cc1c725314b7e3288434a5bb164c916528988a24a2292ec40b24b9092e105824aa48b0824922522b8e8a48aa10cc61904311d763a0875ca3b316cc8ec48a58e862292042c0790109042e326810a8f9b071c3e6414b8396052a360c7450d8109be106826e8edb1d0c3b647718e861dc23b9c7430ee5091e1058246848b082c12241d9838e07620edc1c703b507860e381e0845b0824116422b841208aa113c209044d08a610482288d071d1c341475b8e821d6a3acc7410eb11d5e3a087568877102c21d42fd841e0bf2277c40f09dd0896104822483ef07240fb41fd839207f20fac1c903e91d7e3a0875ea2ab0e948aa434780f20d1a29bc6550a6d49e603c92788577083415d51fd80ea47f28edc3dd23b547de3a191f6a37f01f48df51758b3645d296dc4f10aa14b6627285388f2f04843cb52d7831600a296ac12101414b4e093809ea32b116c8ca52d18dce1e2a967c1bb0f2d08e631e8203243a08e2153c06f04160b0412342a185420dd4153529388da478292fc121013d1fa6032820325261fa492f526b807a49aa966c071259719448f0516587b24592964c06f247d49be2b18538866b0cd41c74831a4de20c2963c1b1003e041a962c6110cbd4b0e2de8242a32b00f4902919524d5153e2d3854ea43b487433251d3801e041a1a3c20b068e474a960c791106d09261058249048e0cd415c524b8b3a492a91fc20b247d4afe439884b916e212a935c4010c2649aa95ac05d0cca4acc95a52bda2de0fa2941c40325054aee03e91c08a1b050c2be450b8a1a142a20bc401082d4ae61018238857719f415d52b7855202428d5c20b23554ad6017808ca507148421551ab867a46aa059c0b30af948fe32b9282a44f19e491347b18f6248fc33152b3a47e1ec2953c1bd254d14c629a8530a56301dc9144537881601ec29b843aa55f165428a52ad8c9610e6205807108714aae323866e912722c444952a98c3613f436a52a78086028a408c8c110220dba3e0c7c111361eb2952c13d09f200f40ab52a389f61532950c6030d594a7e205864b08e610e294ec20b2355146e0db80a28a2f145c2b1851a90c31e6c36a47c3827a13e40c4854d0f86206c430529b8e3614fa212c40908494a662cc81daa52f17cc35647bf8ae615b429c4319807a13e409e8417031220ac45787be86230c64188838e905b20b427c88b110b6154294ac6710d0d4a4e09e8188a3fb0b048fe52918bfe1804014528f8552041a946c4a1092615f2298c5310af90aee15d8287016a09ba945c70b0c194a2602f9276a50f11ac337487d916221f42f75285841609223cdc79b1061487e90f8088812302bc08f8106811f023c0008090a5070cfc12452818cf21ab28f8c1b923e149fe3e387d2a4fb09b41c7521fa43e20b293dc033242949e63268084a4ef100c320851f085549d61f182938b8207e2142c293050a0e3a939c83b24df49bc32f52718ada1292937c86f111d4856200861b09ee105a3aac755071d1506205846d242914fe29f856b0a81472e03e91caa4db139429e526b89f2105a3f2c4090fc9498e1959262a4d31904293842aa4cf492402f9265911e02343d7c86f0f5d498e101925ea4c3004400681aaa4bf18f40328238886b102c21a47e98fd2226c3e0525d80ee10e292dc58d24b316dc2ec51ab80fa46aa92bc1950b7e14f292ac1690b321452673c4d524991c162f7870510fa22c44534c738366339c1d18c6a83670e641c9839518e506be0d98019035d47fe38a91fea4a708240258224a4a30f042d491eea49f04fc0ba524d8b1a1762925c01f019a456a3fbc89d0fed492631d8664a48f096c15a52458c6208b2285c50b0af9490e05780e4a4831ccc2ef424b87b60f7c125514b856a1cfc8a5523f9036224291ec629231d0866100803704f6086291dc13f02f548e60578106a46f45e41c786bd05f948d62b7838e828f07240a3857ca4671e242ef505787a6415a2f0c10704ce02bc15245df8bc215842ef481991960dbc4148818a4630cc4917c8c5101b22b440641df838e077a916c5bb0bb148ae27386c0913f22c444f5229815e0412913c76b0d51489610682670051488e20180690855228e44d88a2a443082c329860ca43f22c43d5521d8d62221a41ac835115e1ea290dc01f0209486613282cea42f13fc45c884d915a213290ac04708491aee30687450d7615f2909c36f103a230440848b5877e0faa3cfc8b50f3e484643985caa41f0e5c1f6441588021052906c8af1069482e821906f049e414a904c5690af6129a3a5c73d0e95481e200861308ae1052902c61308b61992901c6f50eb5480609f8176a3f307e41f183df0d5d47de2e083e30ee5454e1ed9152a3df416c2e551e78b2a106425351db8e8616f43908770a3b307141e580f303d946de1eb87430e161dfc3b8519d877e)) (q (ReplayFast.packedGroup 6 0x4636366918ca82f053428054158f064ee2a09c84d0a0550461e18764a81f0e7c366874ca7d30ecc06b81d902b205949ca8565012600a491293e9024202e2a06c4d90b1e1762063c0d3018e00a2a05c56d0955502625394078c521092a02d16d0e99500e1f5915f0e9d500628a857309554ffe9178764a7fb05b428a47cd8b261f329fdc5b90ef2176a3e6c7cd07e601240658159005146361cf918d0e994fe619893f7901a1f529fac65304894fae1d993eaa7e722fc3b353f18b7217629f7c4e902954fb612690d6909f1f3c42753eb8b264e529f4c0d703b20a8c14e816527c94f9e14e93e58c5608aa9f1c3d70b721ca43b853e1a34e167c14b91aea7bf1a143a753af874e0b6c9d753dd89ca14ea197c231065d4f6e26c85dea7b316449d053d78cd212aa407c7fd101d4f5645d88430b8d4f4e06d82a2a7a30f5c3bf83fea5f3193c97c53cf8b76454a3f8c2f104621fc43fe82b290331cfc38182f110314ec61d593b0a73f0f7c9cf53cd879e1d9489e81eca797195421a53c9908213029e3c6a10ecd4f163ca85eea78716cc0c3842923ba07ba8c6d18d06194f063b38841098d4efe2728510a77b05c41f953bb8d4233429dcc6e90eb54ede40b88c8a76b213427f53b38dce1d6a40cc8190ed14ec616f93af87a60ffa9d6c5b108521c0c2a384e10a514eae2c992e6a7531c0c3b253a78f124e729d2c58d273a15ac28853a385e220429d0c5b70bb54e7e07e917aa73b16342ed539b81fa0b529ccd18525554e5e3178226a72b035c0ef5393809e08929c8c7a309854e3e3128226a71b164c8d1538b8b26077a9c4c07b23c510ae02e84510c8a023441a842aa70f13e42a891e5007a20bc20b4a4d949a03cc5235385808a08a2933c47324cd4a1e3119286a29301cc8a453838c8a08da9c0c14105f9050e0a18174811f185401887ab0f521f7c35881f3043612bc1cd825b26fd00160468005011d4dfe31e805d095e4ae417883c5056a1ff43f8537d8b721dc29bdc0772595186e27e861a915b01d445653798c7a19929bbc8110fe60a02950c5fd25414dd6017845d082d4dce1fb838ea6c318c49b05359809e4d629b8c5bf228d4dbe35c82fca65f18c4029932ea6db013c317832104554dae4298528a6d318ec22980310c2a1ec29b3c68104dd4d9609f831b02f54d8e18e822aa6c3014c212535f805a18dc08b87b18f62022a9aec2c101214d6e15784aea663014c998450f80a2143a9acc62526af0c6c115446f8c9611ba9aac4750cdd1a0e2458682849301f4124446f88de49729a9c64b0cdd4d469a782490be208ac114830f05060ae41c783391bf54d3e14683170449091e32c8246a69b0a0c1c742c5858a0fd4175534b906a02229a4c06b023a02bc9475347909a218a9a2c62f04554ce601f84452672086a9a1c5610a7947862f891e0a6830eb48bb533f831e052a99ec06d0376028a99dc62504514ce63ef93379112492299ac56b0bb1105e27c8416a6671bbc28b53318c9a1894997d285048e08ac8b28228a65b18c4115532b86fa0a8a994c04708ee0282993c63104514c961478228a6474a0c29091f5a3ea20e2960c13d015600d4960532180da06ec04f52c188064b04941531f808a089298ec03d080204f445492a4a63701bc04f531980e211cc050529f80e24a7a98bc04708f2028298ac16726270ebc2ce83f2a623198c987c889235a1052986c6150cc912be31e8251046d12a62548565095d4a3e32280690d624a3c11b48ad859a22b2941c067250519f636c860c85171acc90a870910d620ba058c28b0cfa02c2985c5cb102a21ca984c2fb24554c1e136860ca60b1a04058c0b104dd4c0e1ea83fea603191c94052ff8ad6144a97ec7370bbd4bee1fe82ea8fcb1f947f552f9a30e1c8a97bc37503bd4bd6307865e8fcb1f9497a8fea866f0cdc0d852f580e2411c25c91c30ca2413218fc31f0a214b4e02092d2a5e721143e2482d905a20a2978c65123851fa619585230fd14bbe1f192ed8b82451a975c58f09494ba68d688892409186e30d8416a5cf0ea41f952e587aa07d2971c2f902954b862ce81daa5ab144c2b984a68cd315b42ec466780de22ba2f1c6690bc6199a935c5bb03ed475e443865e8fcb475c823450f8a1e1f92934c07123c5499e038889ca4bf17040fe5207891a02e2754cea71d5215f28bec3d922f9480e310866ea3af12dc82251978c8e19bc3be9184a2ff0314014517b8b76451a8adc0390c26465c90348c18b26076a45bc58f0bb922c62b58514915f0b0c456c653048d22ae307866091531ef4005443b8cb210ea44ec64b087521762c2885c9137114c9334885838e456a441c20b23ad220603a92d490ff01ac92f4877880649a20f9c20103e521d63a0920290df16548bf41d38386074a0f3c1c503cd07b60e281ec90db16748bd47518e7a1d4210ec2010439086e100821a83ab070c0ea41d183860742209c401082507be0e281ee83d707140f541e9838a07a211dc203047510ae201842a846f080c11b4235840608d20fdc3df03f51da639f87688ecb1cfc3b247638e7e1d8a3a6c73d0e991d3e39e874e8ecf1cfc3b3482988b649aa3edc8290fb51f3e41487ce902f21dc40b484390ee21d240dc87710851e5640d87948f3b206c3ce479990de1e6242fc86f10bd20ee437883a8fd722743f547b7913a) (ReplayFast.packedGroup 6 0x36223e1c1cd03920b040814385836e027a14bc29701c90a6e315829b0451015e2b8857700ae06f40dd8de1070a082c91f94cd0a7a37b43e1843b296238d47388e7d1c1e39ac749806729651f0e10594cd037606f40e581cd087e026c3e08029250a102c1928e351ce2383c0338e6b1cfa14843e14ded8c9a0d4c942438580ae06ec2b88577070a37b4a6092669bb71ca429e43859bc20e148c981211cc50e166f0805703760e242b8837f1bda380c04e809b0f8238641c2872f0e6e0d6c3b882eb0d520b621c2ce190f8215c42bb853b07120dfc1c282cf0d5a1cbc6ed4e039c06025c3e092029c0718841c4837f1cc64aac16c835b05d5378602b81bb00d601bc0388de11bdb398c70a8e771cb137862b885770a760e241bf8385297e1cbc16c8ddb8692376c6f08e031bda3c7478b8f0d055e0cac2918ca69c070dfc2b891ed1d1612fc6f98e030a420cac65386a11a2d376e6ed8e131c81015e02b8e629c2712fc72540579cee015c0e581c91c6a01b40d681ab06820cf472c8e131c2939de0228ebc9c2715c42bb8e1310fe14e2709c5710aee11cc29c4de58ae215a42ec487f8c424d4a02bc0570086011c7078e6b0ad215dc2898e7d09f22d720bbc5710aee060429d85690a2639c40bb8e7c80af06042bd856900ae3794731887f1c26028c96984a70ae215dc23c94cd08da14ec1058e150fc938660e581cd0c0a181c0144e1380e201bc6f280571c26396470ace5d049e3a12709d4bf1ced379675e8e629b83193c3564b5b8a2a501a02bc057025a398a0bbce0f16b639aa02bc497030215c42b48577014a027c21f847b08e2015c035806f0a7605dc2898e151c2618ac75e82290536370477b8e271e222d6c7984dc1840618f46f28dc11dc63b749608e189c2715dc2b485130ae2060429d8e131d4a3a9c5ad8eab049e3cc2753cf11049e3a9a752cea5049e3bda709ce27049e384a75ec291286d38562bb85690a2615c40c0853b1d8e3b0475e8e1516b7148427c8b5aa6c704948c952878c5e4d8a4bcc64b250d24ae49580c112f153ae0948041014153a60e581cd041601f401454dd85825372a73c24d0115534693c864d0ae215dc03e94d0a9cb01e419e8dfaa9c716d40f654e1801a0432a6fc60f04a2198aa6ec1cd039201d408654db8b160e943a754d9a2820fb2123c07d048d4d7e232861504a64d7aa6bc7f710453d2e75782531e9552fe00d801d0c8e52fa454c8a902ad530e32994c2a9ab1c4c29c442b8a4210aaa58d4b11cd5534e3c283fea9a348fca5c54cf8c9a480a73bce771ce212d474554cd8396073420480470051532e3bb875aa9931aa439b8770a98f3bf4716861b29523d6a716ceaf26b238b2a62c6d90eb5530e10594bea9831cbc29e54bf8c420e142bb86790c1a1cd439786c09bc33b4476084bf1bc152ce27c91f49c47186c93d8e22a71f1934a59938e9b7b00c40168dbc8643013c19054bd802a1832a5dc51f143d4da6233845f1de547561c4837f039a072408691d524b9017e02f9368a44f193c913524f80a2493a910c67924410c7e204840b090105de0e581c70ad215dc0bb831f02e952e629e91c2a96f18e43325291843e0a723e0c1cb039a4a420c4c7c1031152d63738514800b001410c54b3869a4a12a58ce71088a3a12924c445249152be22f8414800b1f8c3d780049b27364c02980471b11364e6c980451d49498619e9260a95b16a4a3b54ab87820fb243ac597076221d28fac51f23ea49da997c65900fa4cbaa54c31d044d529e207840b0a75529631486270a21528e2c194028e3716fc38d81a70a7952861de832d10430fb44068820a93f1d1ca4ec67f0af94cce0b99332a937469c0249458a933067c0d28028a8db169c39f81c30b0a2052190c32128d91bce204840d09491b8637086f30c19525e12d80ed229552561ed85bf034e07e2a49c48508fe192c8e154918b0a51caa47c3db032607d2a46c5bf032a07daa45c4c329131e8c42b54878b7e06540fc514b879a1a848a5548587b6068c0fa51918b0a51cc8c885caa90713442d294818b0a51cca3fd1910b9951f607584d103da1f442e7462d8c5a143c212947b81be0782a3cc5730ada14f2a3bc1ed28eb1f442e55473874203040ea51198b4e16a460e511588b2115c7e44fb3a22a3ecc2329118a8e302ec09ac0e7026951be1db875aa83f167ca0f54598b3e5162140c395050151b6317822ca8bf167ca2f546b87c20b5e38985bd0ee10b4e16b837d05a551a60b49298a8730ebca1c428184b60a02a33c1690a2551961f08772a8c7164c8ae5461918a1d92a2fc16728b1517606c91a6a8b71e0c2ef5459876e0fcaa2bc3b728ab469c24e875ca8a744dc3b2545181b2076aa19c5912865513e32b8244a89b1b34186544b89da052aa24c58f28394f8e3c083ab0b224f8c3ad5447875646baa22c213061150be2da83cf0e0650baa21c5930f0250f2a20c0751bf5504ea0988b8a87f0f3c2da8766a87b16e42ed543b8b7a2292a1cc16703b150de3158228a86b03cc80554338f0e46baa18c33d00f24742a17c1870ed244f40f751df81ce477aa14c8110fe609fa15ad429056950b63158226a8571c543b854298fb21ffaa13c58d27415096317862b0ebd508e06c91a4a8430bc4109830aa83f0edc8d7541d8b721df42ed541b876e0772a0cc72d0a7d))) (q (q (ReplayFast.packedGroup 6 0x15c191525f82da3b1a713c59d075e389c43683f303f63a24925c15f00514916245848d04dd3fae7f68feb049e3fe291fc04d0909487e8bc9307071d30361e083bd18194876025933aa41301d49425203a2de0fc28f4cfeb1ff2094c1278f651e963fb28eacfd520d6044c7f751c1822e3f528d9c2f7071d464e07481ec83cf061c0f347e1912a1f828adc1091fde2ff607680eb17f940260fc914700e6041a802c3ad061e4d327b3c5c107c636dc0fc91470e2601cc9634f5f803e06c27adc49d03bd3d4608b8f849e9701bc6fd4f3d85da41e279cc0eb0b6607b2798cdb71b8247da793c30f071d3c862e083e323d93c760b881e09e2f1a9c3064f1186b22da2701c5991c053c3613486829e0b0ef48b64f01a2aa053436185169dfb16bc0f64ef787be0b62779c04b26493b8e1d78e269dbb061c2d781ea9da315cc2524ecb8b1651ca319c41b0c653b1e20c85169d830a84152826505d51c6638787190c193abe1d783f29d5b0f1c9e14dd59baa4fa22a7c73f0a9d29162338a449d5718f4a6f493b92764752753c39929453a962d2947c800b00dc00242498cb2092274fc61f26713a2e22b915a905b116c4164e89801e492a6e1c3d51b8514b62d1852c849701f41254e858c6e4bd273ec611296d20be30e882e9ce31394a334e538b62525a727c5b52799392e1da93e09c8f188c9aa405f84a6017a721c05d26b5105e01e8416866f051419b4813880e204a271c40709c5098e10282628f2b08143ca47ed840a1fb26fbc5b51bed37ce1e48df29b570ec46d54da7874a369a720c07526b928960388a2480d301a49c14e3d8c5e52a271cc587281d38ce22e927a8c3700f430d4e2f837250c2716c3b32729389e2cc93bc90ef16449fd406780ce21da711c3d522f521b60e3886c83f707240fd4c238752077218ac3151845387602993269c330eaca194e158b3e51ba21dc07d0875384e02992449c130f3c89f88bf1c11383e1ea94869c1316d46fb81eb0df6060429e4e078b76176a701c3f303be02bc8e44dff82de07826fbc3cf0ec937ce2d693a89bdb16e41ee87709bd30e541f4462d8b3a18b26f0c58928e5377e2d385ca8f9b0ecc3e64dd581ae50e26e8c0d928d137262b381e09b8f168c2c285ca9b8b371c6e2857c915302ac01a88a89b870b841ff4dbd8b9610f43b2452d8a8a14b26dbc5c107c61dc26d7c6ef27f936ae37487589b4f162c0ea4d9f8b3a077a6cdc6950eb9364e388928a9b1b0f8c92f4d85877a0fa2248c491093e15f26bfc0330c26226a6bdc5b323ba07a2125c659238616fc12581f89aef16ac270948b0a5535ce01886151135308e0a0936e895f01742574a458c2620c493d4a2588e253aa4fec4792559261e036813f036e06c24accf6720120944802493b80ee4d8a430c67910671944354482f860e086a3e1c63d00c61ef690e82368f7301cc086478f9cd639f42218e708c43293c0a98a448af7184c9bc429b8c264c3a14bc6130829020e32886ac805700ac731405780960a6a015ce8901061ee402b802b1cb2093472e402b86fe1cbc015869900ae18841c48ebd0522012c0e0822706ae0bb417282d9024a4822015c57106fe00ac33c8647299100ae02b87b90c423b446c68f391ebe093475e8291038238b401582271dfa52a417f845d1eb627f4a6340578e5e53443de88331e2e015ca6782971e7215eca6e85690ae215dc3c7843f0f721f0c6de882e906722bc00e94c2905f01646e68f5f02224d2c93b47c39d7a003470147bd8e5e15c4326857703921ef4205807d253a470ca74853d033649823dec7371e42537439b84bf1c0d0a5e14b812b094611fa14bc297009a127423f47b980ae1cdc6d741c180a63af2041ce8900ae072c0e487c3042218ac75e8291009e52a4006802b044e0bfc04181c11b26367c6cd8d7b1b4e184c22d841709f220bc3de91e511464a949548d7f0d6636ac1a091e90369070674282511cb9020e74487c30c560a4411382ff29523af4029804f0a2e00ac006804b0422015c2b8837f0aee384ca6e923f115e47b429e87b91066020c6fb8df31bb237fc6f49369038249ea419ce471c7a38247218e531c9e184c9ba84f90d6621820f2c8a30da9020e02c80831e623bcc6e28f3d26d2044490f8e228107020c2918f511e0a38cc3099375038346cc95240838382071c0e48083040a081c4c3893b12b228941d081e50e7e50a2041c8331c66020c6ea483380b2145c0e48d731c4e38bc70e8db726d218e493d84f70516100405588331846060c3ce4d73810637246e88dc326d249ec4fec6b30f35020e02c811101564c7477b8f0126d24a8c04180888f7315c42bb853d0056364c6cd8d7b1ae635fc6bb8dab08024a9427c813d0156018429187b913fa1e323e1c0571b0a015c6c48e0f0f8601f478880751bd91f0e02b8d891c2637847078ead00623cc402d85710aee48fc7a8853d0f86377c3d48089087e114421d8f109bbf483494491c11e211f0e02b8d891c1e043c3e18ddf022204546e4849d1e4d384e0e585710aee072403c8347067a46ac29c81b49c1f094c72c4e0385224e3a14bc1c7039a0a5a6c6ced1049a3aba6c4cd8d1b12367a3cdc79b255137b66f68f4b097e377e6fb82531bbd37b632982c32501378672382531c7136366c68ecb049a3ab26c6c25104a63a7a6c4cd8d049e) (ReplayFast.packedGroup 6 0x56e6389926cab6f1c548f655b588321372ad9c68505414e8e1e293a2ab631afc27682fcab5f44fcab85345876a1a549a29174aaf355e440e430b85e20c2aa98c3c32a61528617894a0ab5b56743b355ab89ba427aad4c73322e9569e30086070d515696304802705f9477e89f88bf23bd1da62d68768ab471b9c8ba557ba2c245540a6957a9b370ed46cd516b85e245aa8c1d561230638e2ad0c3ef22de5582acfd2d122e956761d29138a767165c9d9559bab3635a28cdc1532335566e3508cccab330e9c1ff556faade2072acbcd691be6357aacad13f2b01564eac48d92ab23124428855898b365622ac7c0eb183156368fb82c725dd562e3429446ab131a3c3728756a9bb0f74a6e467d8b361d743ad86890d1e19f2ac3c64b0c1956163738756ab071ddca77550f87b6543a13ec30104f9560640e8de89c9f03ac727557f87ba1c54abec77f0ee155ee3619144aaf344fc61995251a3155de27484e705f955d60e4874307c6170497791f705ae07e4a7f81b1028a4d9e1c782cb85964d9a918c3c90e0648c46f95573829e05443ce5571879e3ce2ab5c62b2ad555b6312822a8fef3b2c3e587f70f8a44fc06083a52ad955be89f94e2aadb09f41b38f39186555ae022822aaad31a648ff5567aa6a15cc8f348219042455aa26c1532899559637586db1e2d558e1839154aac30e742c4815303a546362c581532319557e40f8d84a3030e942c587c7228646028efc3cf23bd3b761e38edca303369c8c0874eaabb062c17e555b8f8e074a9fbc05326591f263e4880506110cc60c385af06624fdc0f5516b87d245ac185519ba3360c32aacc0110032027aaabc6eb0c19540e2c583a52a06369a9a2c2a3053e012c9a255558ada129aaa9c40f081214429dcc3b127711b5e2b691468da704547bb45e58dae17943694f178d4a3c5aaa8c2d505a201d4914554f80460054072554d8b6a0f3c0f5554b87621bd42cb875ea9c70f3ca715549884605cc8e255478b2a12b42b98518aa8b01c405055438ad607f2aa0c42d090554fe25c8766aa7b09ac0669206aa7716c4a2955398d32039c169553789ca54d620c91c4aa67189c34b5531a2721d9aa97d3f7065954b631586968ed31c0c3b4527d8e8e49f2a95c4e52a53165420c85108347068c0ce8028aa4f548c03c82ceaa4b0f1c79c4327879216d46fb832703d546ce3a291b2aa470b5416786532509532e2cd8f7587621ba4a6548998b2a22627b9cf811eea093c7b9552187c64d8aa80c00d020d4d9e05a9366a49753e4020801701c90a061408de89d5f166c3ae86892a013a26276857c90db3b8c1d781c70b3a4c544368e8924963aba3ecc6ef0b321f628adc10f22b550ae1ee942aaa3f01ec0d847d982e245121b7c7d906dd547605d91a4a48b49141c742b184620ac2a8dc3c307dd06ae03981aaaa331dfca77551780d6027aa8ac5bf03f9544e8af9154aa231654252550f8b7e069c0fe55038f9e540a5edcc9d01822f6aa86c5750ace144a9f6c5c122d143160768118a17b1ba48ba4f879f0e43149f68fa49f0f3e1c128825321794f062d893c09117225444555018e8236dc8fb85c10c9e53227c8c3ad061e54027c3cf87049e3e42a85c6530d55032e2b680cb017154260848fe8aa0f0e948b046dd89d61c3436e92acaa0b47dc3968f20a8170e94a0554f5817653d2a81c8bd0ea15406144838ea9ff07e40399146a9fb15ac0fc54fba0a63fbc1579072a9f3010404f4f9b80da06aa7c7cf8f1f3537261d69005051e0c6c6e4547d8b5e0f3c6f9818728f953de94085e0a9eb1e946d354f389de527aa27c06d03614fd69fa944f0edd4d6e2e0935aa9e301bc94254ef8e2a36daa76c4fb0e9953a61cc91d7878646fa78ec5991e3946fe1f7881d117e4f1a8a7d14f23ad3f26a2791bf1bf601e429f4f8f9f1e093c7e454018b2a50021b6c59522890ac6158836d0659220e2e083e3110545662e091f71b6e07e48a386990df606040739158a9bf0e643a654dd8e4247b2a6bc18103d5534637d8df6a3d32ff48f454cf8d4e090aa66c0eb22e10a06a6b8280a99345a435b54c7a4fe3ce232bc6571e41530e1be82a4a983158c29d53c78b624f1aa5fc04d0a2552de0358073037d52ce89f948aa9634a7429f54a987de528e40e9497a27e3ce2a45c3c11e7151f689e81eaa8df158c2b984aca867083c9515431878645b28efd43f23be538aa07d1831b4d502e8a187c70b16369c3a780bb0d0a4d029fec56128154fee3a38269071d464e2da9192a5af064496b53e980d602829f0c0e303b145c68b887d68abb16cc0c393c30852157429753cd83164fba9e1c4cf0852130a9dec4e524a94ea605d91faa72b162c3a7538f879607b29c1c1cb05ea458a9b4c58b074a4da40e9537585620db419952d382024b4a9b4d18322a91e6e359879aa6c7451c0579008a6bb17048a9535ba6a60e3a9aac82723394d4e8a380b520114d368a081eca69752640fc5339891a4022993c93f1b25220e441807525d94c968ce931d903a4a5e89f91d8a43f17c494b438987060dd41c4921ea61f041416c530788361202969c0ff00514b1e0ad8028a587120c24b8480a58307e40a381b0a55b0bdc360479b8f36186a954ca31145a1832952c71325854a8e17a8028a5173c4467a4ed18b2a10647688510856b47641e582b4a4c3)) (q (ReplayFast.packedGroup 6 0x4cfa371c6e324554b1e79083e30a6e07e25e6c5830b0a16045e651ed86e247b288dd11b224a114c7dd52a380864b1c0514b91872e0e541cc8b90a1c301c402280a0a1931f440f546d39fde1b4c83550bf8b5251d40f54f9587824d32793c04527d10c5e18b8f269f1343247c4824f04a63e527c4cf8904a242fa864d0c91f820934870527f87060dd419151c1a0d647047bb5237832a14ea917d17925460e3a90dc3992809367e06c8d9ea3d316a41e091618b9a1f440f6515ba9b207b27f6c3cb29590cbe1e2832e9fd3158c0a54fd38b520f04a3b4f679086173a54bc39507322a5a7b2c5a30a513d7e00b8f5e9ce3558493f8edc9cb30064006817c9c6b1b6caab43ff87c60ffa6e4c5972b09338e1e183c1186d30660e481ab03f90ace12d82b28a87494c25444df89be150a5edc5692b1600aa5d3c3a50f8e450c6d39395017656ca0bfc17f2b9505de788817690430bc4ae6417782ee57a469b8c332b2e33d2340d4a31bd10c7e929939303b1088e2cc8e7083570d041c7401f803e06aa0bbcba706b205dc8b087431b6e47dc1f192ef0b82088cae58a31174e07e40c583410d020e44a7781810df60c7a340c1c722f20e3c340882105952e9e8b083e329de1d0c0bb85c10446572c0fc94ff038e043c1a1814506ba0ebcaba838f22c64d4a198c5990a25088e8b0810f04460cc2410ce5901bb03740b281d886870f8ca7782d703610d061a18bda863f346469b8cf5050b0ef44104223a2c236dc8fb864f07c617040bb81c7021e0ea497794ff2b1a05fc9178dc929ed05fe6db83a907c617040fc834129fe4bbc8fb81c70e862f6c1c782cb050a076416b91f082ef05dc18f916102fe0f848ad417f983205dc087831f02fe458416b822320ee1dbc8ad82650d4e271468c8ba720a60b3c195902d00e6486c0da4ba7810a4a7481690690a4e357a111d16105ae1c5437d82228fef3f547bb81111fdd0c7e08791611832317c8fb8db70c9e53bc3fb8f1107c60b5c2e0817725de1cbc1ae920b0412338c71a86a50202470c5d38d49063e4c1c6c94e359b8217cc1158d33801e5402671c1bb03f130660bb817f22c20f5cacc4bfd801e00340824ba7810e57424cad559289d040e022809e803f007c00c81028663563417541779e224584087817705d60f84ac683310ede0b1c4e2899494334a1c31794bc835b083c012801b035a0d224e2c35316d126567ff958f174e3034abc83e886634584087817705d60f8416b8f110df61c54ac68d1927f2338c69995f51831088e9fc8d3682ef05fc8b0810f07ae0b6c16b8f6706a20d6c9fa81af132a0a0c0bb8bfd02123fa47f68ffd065634620bbc20906a20f5c16b835b035e0e9c788810f0df61c2c388872f066205dc306822b00222ff408482fd1bba4fea0bbc3a718be0f5c9fa8f110e86043c111863102ee04245fe8fed1ff209447b24177aab2027c17e817500e20e3c0bb8e34932b3d9c1a8916107ae0b5c1ad81af02fe0b6c9fa810f132a2ff40848fe91fda3ff41958ff70a4634424cac17f05b6317c1a88f670e5e043c08491e892c30bf41c746e58d221b943ac433192c226cc4ca89c514320f2c1984f67a2c205fc16d810f29de0d6c7b34eaf8902137272cd2d31b811fde1f1920925d91ae69cb942d0ead05fe0bf810f18be0bb478887f72b12089c82195f919350ffe0e4874322f23aba0bfd16107ae1fdc1d583ff193645840878c5f05ce0d4478887f70756578c1eb87432516084c72c91791fa61dbc3b882bd0d4e1a942b0838f288e1d6cad286b902fd3f4e8b087430fee0eac1eb8f1118be578c94582131cb245e491b8fd301821d74344868f264d48de8b087430fee0eac1eb8f112bc639648bc810f2a9e1d7467bc6892b250cc6178833097b7051435e47f7821e57a41768f1118be1fdc64e8bdb19ee3f5410995f68fef326c91b8bd918be3c443fb95f9842633d291bd16123ee36dcaf48b691e220f8c2e081c90e864bbc8a981f90596062c1dc92368d7b1af417e55f7a4a6410aafac2f1078e0cc2917d58d05cd1da61e487030ed248bc1974b77838607145bb55f38b2e1442aeac59d02ca5752af8d1391be557be1cc8e3922be22d2af6c18724614d2e2df934aa2c345846b45597872654761e094a8a7c30ecc9f051619e2233d4a8e91352a3a366c5b495e91a6e2f646b383c307260fbcace858b2306207c6ab87c7228616548b0874d029a1b0c8a295972bd70d4c68c4dff8b320ecc06e8dfe9c97392cae555e986b62da2af3c24f1f79464e1e69192abcb16fc936551daa3a043c1f38f3cabbf577c62f551daa3a4a2aaf0c21320a15476af0951d1a6d577e1098c9aaa3b317c64d8f1104265474aef55e3a72e50b43ac55e198be3c445ec8c9b0182084caefcfdf24a64142aeec0bb234d576e1099042a3370bc48cd55d987564ecaaebc04f0539575606f81daaba70e643a755d19f463e942278f9e8d77195435d55cf90a214aa99cc56d2671573612d839b0fdd572e1d493028ea30e7c3a855c9a8b2526c0bd43038fea1fbc181827eab8f0d4468c4ba787260e5c5d354c5876a53129fccc0d1e2233d46198d5f1a323ce4178818727f157161da838eab874abc2b995b4aac7558c8b055b58b2a12b4ada84aaa3370e748cd9560ab83008400d8102ab7f4dbcadec01f0032041aaddc42300a9) (q (ReplayFast.packedGroup 6 0x7941c38625255637ac2208df1097e3cb26f5cdeb097e3bfa1c3d641070d379e1c680631bce189431896411e25379e44b8e77071a01142bc856704520a3c255489780c604ec1c68381071601ac03782cf0e861abc44b8f0b1b9737bc25c8f18912f0e041c582cf0e861abc44b8df1144b12d46fe48978e861abc25f84b71e590e36031843f07160de41ac80a5025204b473a838d088a39b470e849705450e36031813b00d60d6421f80a5025a00746f38e750e8e1d141048e870c4a183432384bf1d1904ee031843f027610242fb85ff2c7e19bc7998f1308863be21c3cef908823ca209dc43f008a02841c58579070e04eca75812301710e1e022843f014602841c38575041200a41c6813b29d61aec95181bb029504ee21f80450146018c2b3857502764fdc6d79360871b15e42b38896827704ec1c68f0f08823c921c6c45508863c2a09dceef1de2112477a4063887e15e42b38063027643841c688979cee04b409384aa871b10fc031813b008a01c405190e108160e2c2bc8209071a289409180b900521aec0ad92688d770e2c1bc8225045618ac151438d871a590c21f80630276011403880a30ace15d431893f70a8205b405385148cc33b8431ac4611dc90e36a578e8683cb15e42b381c12c3a12aa031c1e5295e018c77c843f26c24fdc18e8f4f0aea1b0c18d92ae83cb018c21f846508ce372c31a825103ca472c75f41e588161d1c2bc838d0ade159c10480531c3a18c49fb963d26c209c4ac786bb05fe19442788ec51dae3b4c94392951daa225c35981e48c6b3bd4b1e86511e7658f431a86611c3a09c44448893252a592c79581c11dc137e677d952d1db5372e031843f1dea4fdc9b086ef1e5d04ee03194af087e36846ca93f726c204ec30886ef1b5104eea578da12c9e372c2f680631b2a10fc9b084f127ee0bfc09d889711461b5418e8da89b9708240318d950c62563c6c782032c7a19446d2856f0816159c3a38579071a1aec6d6863500a652bc6d0964d1b32125c09d8da3112a19c443286b3250e36a209dd63d0ca2369470e8271092e4a546d1406380c6117c21f845b08ae36748708f25025a3b92031d4af087e591c6d0807123c252bcb238da1087e01c402290e108160824ac7822b1d9a018c79484551e65018e10182ff08020e2c2bc8123025237e46e580b900c600a4951813b1c5222a427c8f32a95f082431294aeab1f1d1c3a2840b2b1d594e288965189ee3512b03c5832c0d4d960279364ac9f3664b26c4611b39592e24b8f349e5f183c3088f59092e3cbaac3c033052d52be3a387450816561a016c02d0c1e52ba762cec51d7e125c767552d8e8e1d04a9656498e8e1d0c419552d852254b2b23c45d1e65591679984531b39590eb218ef508ae3c92b21c45b08c23bc2b20d6410896115c77756419e161114778563fac7e11142278ef4ac7f3c3c22d8eeeac7b1d1c3a28209081218c4306563b8c2e58e627b8412ac6f18ec31e8ec2ac6b184c3088f02ac6713549b0560b8756582ab18c06f0141492630992488e13147c3208708ac5f19c413d8686ac5b0c6c92947bd8c7a1ef2b15cf7304a609448205629878216a482f51e981d613448f4541587621644a0a5627903e20943e391431086589642e9154aafb0f5cabe56238b760f540fc421d8076187410e451b80da010c28d45358a6a4f2a2f5c6d50bd61a1ab10c0d90951587e24584aaa9cf00c4a73561d851e387290ec28f2439488e23d866e8c8b1914911561ba57a44c2a29c3c30b5a514ca0256198b1e4e82b0bc58f0bb5577eaef8cf4ac2b053428b56138ae6159428856118ad6175ab07cb5d16d2152c5ab560d8b2a14423acc3ab0eb14afe95f85c8a6970f549a5560b8f0e1d6ab04c58d228955beab783f0ac0f169c1cc83c320bd58161ef85c125de07e40c592d2aaeb1ba4aba4cf78eee372467b8db6abb31e14aec560387c21dbab00c64b086957fea4a8a68abfb161453846838d121a0aafdc68f0de21d7aa09ce390d9a504aafcc39d03a507be1e781eea8cf1664a334d7384a635ca49dd37b12751b961da86e483cf0f1c0f353cd82ba4f329e3c3cd278d57de2c68e06905f00ec4174dc3874e370a9bfc25126fd023e128808e8fe30f143f848198792206218cc401063157d61cb922aa7e7169c9f985ca97c73144626947d17c532be1e183bf077a32baae8cb0b0a962c22ad9d47522363eb67d684571f814a6e1d081d48337066c94d55a587760e3a915d2bd03a9056e0ad922a9fdb03a47f655998b4e16a454355978782483a9c7c0e9271d0f961f2838eab2721cc2e64d238a8a348aac7c6590c194ffe9ff8a54ab1b0d1c29c50dd84a6093486e5477a8ea51daac5c5a720bd56161cb905ea8ef3eb4a3b8fc0aaf315cc2b28514aaeb0ec43af53f3a7e621c2aabcd290a9634c282cd05907e1553e2cf875eaa030f0c2a754f7816a0e3a78ec3af1e3941be7bb906f04a2414a371c2f70dc5444622f9110a97b02eca56c39703a951d6a3a9117088e447aa3bc4451f6d51d6229845f221950161cc951aa7ff152c52b522b89da48aa9fcc62308494fd62c185811a5d0cce1e493ff06654e5e5a5854516994e561e1921a96cb2d7c2a28b648dc30ec4370875e9b7b169c6de53538b3a129299fc3bd23dd4c9e2d487a703d14c1e06a8028a5db18ac9c2522b85ea) (ReplayFast.packedGroup 6 0x4fdc18e802d27ee18c471285670aea1454b1983570e821d0c3c58e9c870b222c7424347885a14e219fc3a522da536a195c46d24d10c6e2ec878a8277029c09d41e5899600b40f28e66851712dc512413b9c4a4aba031cf13096a3d32016c02d09960e1a01cd63b235a222497a402d807200b40318f130e6e3c8a031d4af1d0e00e6016803900c63bbcb248efe80c700e473c831b00c501b6036838480c7018c09d96491b4904ee23892cd1d19018e145860f005a018c6cb813b235a222432f86392c6e4b2478f431b8cba00b403180810636105c78d85670aea3c3c2409652863700e420b96491eba0cac769863d06350cae94e833f1ec218e418dca451e750246128805d0f7900e673c831b068e18dc145860f00c610544448887235a1ac47338417065602446ca8da90072186c6ba84371af9024620b91ad0516183c03180911c863afc76a80390c3636fc70b8437851e58b2048c28b235a153420b860f00c61104048820304a210dc25740919d7e378c01c8077012236fa2a6c063055212bcac38ebe8883183c76a8441055212ba20bc7450e82105a220cf031c0200e403b80911ba510de15491ad0c6e19c436184370e5a225a21bd1ad0c1e10dc359897710f910de7838e05007201dc0488dd6882b0a2c3078ecc868f0a2c307802d00c60d1c7778f0f1d0a22248d688291c424db4b1c8f1a868f05ec733432b8ade15d432c929d00fa46ac19f94b8863700b473a413b805a3bbc03185670aea029c78d861b1c42144409d428b805a0a2c78a952d1dbd0a2ea57828b1e9254b4773428b8e8e1d0c4198e672a5a3bec7ab863702f6368c019828b1df6018c79a831b1eb24db48ca8e2a86374ba490a428baa5a05ec6d1803300c61d1c3a2820904a23b3c32c929d010a2864192833f1c923d648578f350a460a2a0bdc471025a4382033c4bf1be100b60168386807300e420a402d8e8a1d0420b817b0c7600b40338441084e018c2b387410aea1444b1a83471e061994443920d250638fc21b84fb1c3e0cac240831b189110de2ba85670a22018c629854d09010d1e0bd802d00ce35fc2ba85670a2218ec031834709ee13e46d48e31065648147288887241a4a0a1a3c5750ace14440168c5a82f71104743402d8e8a1d0420b8441005a3be40bd8da100ce3d3c719882b241a4a247a9872d1ea900b631d817b00ce018c0168d9504a23afc76d8df92a5a3bfc77d8e85110e483494492831e0e0d1c71f402d8e8a1d0401684178c5e4db418e950d0df100b6033817b0c76184c031802d0c5654b471284171b5220c46be4417948a3ba2016c0670c76018c0168ee909ee3b12016c0670c7605ec0168f59148a368a016c0670aea159c288844102f6109c240802d082e37146d4441780c65942016c0670aea159c2888441084e12040318df9005a59446d4402d80c6105c7ae8e85111246b401684bf1ba6390470044178c7629120bdc0a7088205ec743432b80da01141bc8567036e040c900812903bd05ee03385750ace144402280630c7658d41958f0302f64a0c7289321025a3ba20bdc063106e46b420b8e310277389418d817b0c5604ec9c9432bac6a18ec0338063065649cc941432b865615d42b38511008a019c03187470e8610dc2a68ed71c7604b40bd8e0b105246b44448e85231639322a6c045264204b473344379c7e4c840968eda865710dc03385750ace1444195854d09ee13ec71f8e1f03764d922a6c437065615bc21380670aea14e42b38511008a110403187090a3e350c39c854d1c7e1aec990454d8a3e018c2a6885b10b246b49069215000249da384ce55264204b4775454d80c61532195c0672c6a18ec0319283106e20e48d6886b2c723c1c75f86b306561c2221bc0670c76018c9648437250620e44358ee509ee13ec7838e1f0d661c2419294f10be23892772c063264510de033963525920114031838b07023b9472a8e3f09ee10da35dc12d0d7510de28f843723e91aee02287410e86136c094878b06ae1aea772c06f26420cf4091812d2a463d2a76bce3b2a5a3922033c0671e821cb47a348319062186a624cc5718a61b34624417b808a0c6c0de955902f53b36031865e9d8b184c32f8889235a104a714c6ff10f9233625d884480cf110479988cd00ce3cea6fcc7470e860b0ca8540678e8e1d0c35786a90552194c03388870c82018c32f86130c1e37e2033c063241a019c3588ec9095e36740228e451dca04b499048cd919a3d1a712c04f26ad233671486fb0d32110421388cd0cb61904031856f0aea3bd429c86130cbe222444391ad241a019c7228079067a47c4712861b0e663cfa714c4411e6537f609680a49b8b094476a48cd8c821bec22084270806018c2b785751e663bd429c8613119a18ac3178f351e7e19c4359865f1112221c43e920d0406019c76480851c89233630980630e8e15e43a2856f0ace1d0c2ba82090c1a233479a80571b8a37ae01c8de790621052466c671119a290450f86fd229d225e7848f4724f63d8a220c4410e6e3bb21c6c6a11a9904ee1c583790719018e09d80631cea361c2288e80888315e42b3952d243a12b21c3c5790ace129c02b84a48277018c022813b2ada4fdc1c3963f1e250e36094812d05450e1e031813b27ee0114ab68387088a3a1a1c3d63f1df104ee09d806b00c610fc1c688971bce))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfe1c983ec9df70f7c9cd4ef9904e52aa778c39924a13bbe2df80269ddb16e43b64ee5872e546a4f2ce8d13c93b6e1ee87729daf17047624ed58f0a366a767c3d305b64622766c0d705393b163bd88a49d1b0d6c4904e859f1e093412990e8934326848284337866e0e3a4e1ca15140237cc4e14e799fae411413d908e9ceb42d484a84bf1ffd39ae2d385a3145139568ef914c9ca30f5c3b74e4d8f3e1d3a724c3cd0d4203b49e04e3f82421f92719c0fd2a1d38c643991329c570f242a7402781fa009a140c3c3050138063bd91b89baf44547d9496f8b4e16a44b74605a2e207b22ffc6050bfe287c354488585b6221250fc015129628c24fbc0fd25dd252e00e892091ef0e648f746f9a28252aa2f5c585072e58a2011c583073258a200ec11d147600742cd8dd6803b1be450f811d14761c245068545003a25142c285a3107227dc205840912ce008c2e4819b899617ac4a540238df2287c438913f1dba066a00ec11d0e860cc41ad840d1c021704011801d020a1be450f8a0d147623dc4b385450eee366c07582ed200d103606c91a7081938862c285811271387e47b84d313ed385e3bb8d9a9baf07246eb4e0b82a63712702c3e305ad38060e3859d22d137962ca85189bc71ba43c28e149baf1d0c9f6433182d20cc2502c40b081e2812427d561109e140a6e9c4bb0a51274617e93668bef096c15ac0f30569170e2e189d0881b18142fb840d0812167406c84ad1c5a1a5a6e2c417203536fe2ce80d903c10cc6204840f066136a61db81e09b430f8ca434d7f8b3a51426bec4471f01350e1f1900898a70e7c8b68e38940b16fc91b49d18e82071c2cf9168939745bc0e949bf873236124d9c7c710d526867c2824d20c9047608e835b13c9252e26888f6927f21cc8a18e38823b04741cc8d8503370d4c4e5411d86b20054204840f103e450c08e819b1366519c71c8a04833704744128843103e450c1ac819b081e160ca6f86c324aa24bc2d18a011c7226b2497c8590b95066e1cc81a708161be40cd893f13a2102c0cd840f081224bca3389c3103e0d648a18e39134124fe37c8399034e1024207893f18a6252ca338a151b0a207c8a18e3906b226fa49fc399034e0054204840f127e519c5028d85103e450c71c83591365314e2d38583077a0e64205840d0812103c6c28ea7103a209434288bf108650442e686fb099614e42b084a493a336141f683c313a1222e2d39410887b10f42e340159116516c00a8a3a98930b6c8d04a4589aa177a449c3d526e122161e992189073224c41c8884944b16ec50cc5930bb5221650c840b110a116c8464a198812110c227908092ef1c948fb490d87be521a46dc56107e5225e3c590a89127102c845843f0bfe17dc33784092142111483f48858816102483d4837a8ea1144233845d221d1e3e2de857c8e63110c2278fae8e131b9c204840f2be51be62de86f88c5f1dfc6e1411d834e2512013c3df228d00560d380150b26251200ac88b034e177c317878f106e1c2401386050bfe102c20485d9245a11f435485b70e56005408e84b52165005630285ff0d52102c84884b91fe600544a2411d896e12d47fd90a3002a147c49e40278816102484b90890bb211f42db872b2976427200ac409081611f423f8027003a00540118105013a047444287312aa5222e26a88378c5e27da3c7c1c7126a13546f2462f88161024317888b0f1e20da445c40b1cea111441c8e86906f20dc445840b10720c72445c40d081e174c2ea857c906f18bc2059095088642a2317c62f0816102441b41a7834e102c2048839111641ec840844f20fd222e0d388391116110c22290a09117069c2058839211a116c8454839881620e439b9094907320e42218737215120e62048737210d20de83d844920fd1bce22a84431f69182610282070fdd069e0d386090de627da37cc40b081e53522f5c09d08fd069e0d3858b226617ac20488730f8e450c41b95071b4e4554a6d814d01761b0c3429547141917ae0d3862f0b1610242f5883910e644cc30445eb941a069c317858b230617ac2d285cd10e61f1c8a1950722aa13ec37c462f911618bc20485d30baa39b473591689117102483e46f389aa1bca0d3c1a713ed21ae43985a50b95069e0d384cb0c121bce2c786f28c1318142ff85f70c124aa22f5cf111365069e26584090b4a069c43987c72286369ca6d80bb0d0a12a20d3c4cb0b16172c0d385eb10b3287c2a28a0c834f132c205840f034e1bcc2b085390e2629020d3c4cb034e17ac50648398f8e450c7809506834f132c204840b08fe20e40d3809d124120e61d287c7228658920d3c40b081e230c41c86fb1bee1d941e488590b7e529c91b81a71219216626888da9073132c205840f0a72158437948378f8e450ca8384fd22a920c6361814d26d11c263a185b922d11be6204907e8de7103420486f3094e1a1435dc0bb281e536a317c409210d17ae2068409081e16542889511094e1b0c34280bb2a050ce6020923e866b0ce419a454d9112224c44f85ea811701bc953405980b20454232808a888306eca27431d863a428484b844b211510de21b902f0a46424a21bc5210a3e40ca20bc417202a13dc80f441789f613e48414415896e3ff21c3c6e71d1d0c7618e9099089e422218ec461089242320f2c5912c1500b60f28e79005a) (ReplayFast.packedGroup 6 0x4aba204c12327d10ca603892928637160c2d38e4c8473318c0798bea846f1384119c5872825080e018805b011901be78988b280c7209c6c240018002146a01bc05d29cd00067338e9d000220e401b83fd0e5a018c127806f0466080c6fe81bb037a3a5c7408e370fd23842119c24f0c7a00b41bc846700ba114c22f8f411e1e3bd4b248f3b0466390c11b92631bea0aa4722812500e60ba424b85e084671ac444388ab2c95080e127863d1b3a116c6ca82030fbe222445584971b45080e12784971b46086424c8d7480df093c31e86651112221c44787df0d621ebc0378e971b0e498c6fe81bb1c6d01be127805d006212bca7381f30552043c8f940639d3a0ff43a0874300021e2c2e2872d107200dc38480631cbe3a0462a82531b0e01bc045812d1c224ca49c38e6c80c715bc2ba80631d92080cb22843b1e1d018e2b78575089e116c2338063040610ec6cb420380de37f409681bb26522164b1f40639d863afc6c78071008e017e09680a080033a7428d8001006f1ccc031400180023a7402f831b0a3608cc72f805d005a00dc9bc888f0f5e1cb475a80678062023201bc51b00be0c6c00082331cbe12ec11c80370a36017c72f863d04061f7c033887c8473017c18d851b000208cc4b9403780be0c6c28d8001046600dc3a186ff18b108d690983ea80cf3a7402f870900ce0c6c28d80010466397c3a18d4d0c7a00b439d8665110e223c35887af095e1a741308f2d1d6235c4018821b03e601641cd937e846700b412882531d4100de000851b06363a74384805f00ce00b401b8eb11da6185402e8238806f000428d831b1d3a00b411a805d046600dc3968eb4846b017c72f42338c6e00b402e92b90d62221c73e80370e663aca01bc615047100062e1851b06363a74384805f00ce00b439d8d911b32363c6d28d8b1ada0ff431e8615049e4c3425a8889110e365c3ef86b110f619846bc80370176047c204800100ca086c0f98d8104e214dc6d68233046a0aa417442338736001c101823306520bc42b38e290d45159e33b867126ed10260168d8b049e18f498688890fbe00dc03b8615256e1ef201bc02d1b161d1c2bc85670e8235d401b821903e6368c13884090d2d170e28d831b1d3a1c2402f8067005a0e2c2b783810e8618d416c8e5f1cb6451c12785c28cc30abc3e14635805a198431a8e6707fa38dc72f8e5b00ca0bac30a824f05521ef2330d2cf0c6b0484733451b8e123a1a18dce9d0e12146c18d8ee68a373a7418d86608517573440f406786363b9c770863506363b84773802d1d46185475d824f0c7a1a64399872d0cca3ba47758889110e1f7c358882f24c6386c71d851b111e1ebc44386b111121f7c773802d1d46185475d824f1ade1cec3a08d91006212bc62b805903e6086c12d83a326fd018e01686150c223aca02fc05f1bf2399a02fc7092396018c74e87091cce472c497802d00be411c7858f2d0516094c6cc888100cd0a2e3a18c590d4212fc62282c11be1017e74e87091cce472c4978935127a017c720828a80bf00b425a8eb11b4a373c08b805e927b00b42bc856f0ace1d0c2ba8d971d523c641298c590d4212e462282c11bdd24d6440828b1b952206037888102420b048e9492f8636472c497431b8ade159c3a08743063510ee8d5843a86370ff418d492f9dce3b842258ede92431cb429e48598ade15d4964843b8a7a10ea031c0631e5120e60168e5a8e131cdc74e45ff99921a846b2438d871a32fa2e1cc59188a066c5f244bb91124de2207c4d1226510361e083970b0a48aa205c0531c3a4d0499644098c52129a198c01501924c1a0d3c01501a245fa08ecb0b161e1514586401d802a18ac9104015802a28c4490801d0239066e9e3913d23b1047600a8a31097625bc490840b0812069c4388331023a16140cd411d802a28c42068581141a248408e8409081e519c4a3440d92420cc40d38871002a28c425d896f081610240cdc19b0b990cc60d388711072005451884bb12de24842e18935066227b42c085cd081a387a2e1c1a7103a17fc4f241a7802a28c44f285c3034e16142058a41117e222c37d913f128a44bc0c0853f097625bc4a587091e0624ba2e1c40b1242279400a8a31148222fc44586fb227e251489781810a7e04744a587090b86216449e85272115252e00a8e8d08161e2c51185230a4e44822e1c40b13ca00545188a41117e222c37d913f128a44bc0c0853f0976170a4a2c9670977252c25d8921128a04744a3c709128d252e79184ba928b069c51d8709097524e6268905e90b324e42a2893c8977287c25d8945002a28c44908a051cd612ec710892f13ca21e441385ff9dca290225dc921081600545188a050bfe04745118a110a8a12ec84545ff924200545188a05081617fc42c908a8bff248400a8a3112962814a2f8e6b13ca17fc5008a29135a16041e1839320b624ba2ffc921002a28c44a58a0528be279425d8a1513520f0c1c983ed103a22fc1a989c2897724844a58a051cd617fc2c0854509c2428c73f8e7b09764c2a797c2651df53cae425941728b13c9607e948e9e470cc449048cd8b5a1cfc27085810b8e21c445f88510eca1d8c294836911993c7e2e695af10e13c6e40e94aa9e2b0f0c2d388f78b0623da789c8bf278d3c262c28f079bbe3c0e43c88271dc93c0613282dd05a9)) (q (ReplayFast.packedGroup 6 0x18042fc820b04124144832824f049a42b49118f84815b02b41ad89e0815b009451b80ad11e6258c9cf86430efa265ca748a3c8c874f3c2dd8a192bee26dc4a089c702ea2822056c0ad05570e64a5540ad8732235405689b683ff1634a0e40ad903e1f1c46e8da72a0e450c40e83c1038a0e6439e820b03fe082419f956322aa414482086cb0d8e0c143be872d1022413c33a80ad04ee190cad3904d0556233c9e248dd903e450c71c8a091ba2250246ac353103e450c40e913f11ba238476e88eb122223542c993a10e6638e49de88e69223450c3e3956111ce1634abd49058b1a13946ed914491fb2e9caaf48d187820f0c4b5417585e24632082c3e10d5900963c18591004a0edca0f8f5b0bbd00964db8013004a38a40ba8e2711fa041471b8a08820b1e0c4888e3502a6078c3a0801b00422344ab087c5227e041448b80eb076a24147e64917841a083c0758f391bb25692488ce3b0f0616449d085df122e136c2a389109c77054c80d4e378f06164437385151c6e584247ece2911f938de3c18dc90dce125c28b4e35802600846cd80e49c530d4c71487830b224e8450d4e298f0616449d08e07283a18043058723004a006c0da91c30a4f10dc84590a70a4e40c2713c5910f06381c4b14e218f064f6270fc6e72289386e2de95b89207071c3a083b722f101960328353120501960878351064a0bb40324e119f2a0fc230fd071063309ec82140658416414c10490430416482c009801b049a3ddc99080a1013e4c6498b902d20da10fc0de906920ce019429090130c3e0c62482c8fd01822412701c71f142920de35b92ee8e631334561467789a2296a16ac2d50cee0b3a379c8372b661bcc3988fa89bf353640f54df58e7a161c40a4df18b7617726f7c3c129b24e3a6d1c3df22f5363e2d584cf125f10a42644855a52e1f12341c3c1072e44e2208c26d0d050a066c78d01082234644978ab30502303c6d191e8850337bc2088d19125e2acc140840f0b06215468d4def90f2209c6c783f11a0124be1408b4328723364a348d0b234e346c71c88bd104e22ec42184111a32363c68083930b4a24bc2a28d131b3e0dc4a4383ef0782303a6f6c3c3077e34744fb8caa9bab0ebc6cf4dcb873236b677c88789b4b3ce426894cc9b3b152426985ce98af0f7c07e81f4850303646c78d01226a31f41ca84111a32367460782811956169455984d101be315c68e83c320be368e2c185811a36342c1db81dd1685315e4e3885916850a061548d9d181e02ec2088d191b1e340406c9135019a2acc63e82e91a86347414090790d0a1e2c1db902b18ad350e2e08d429b3b44d46ce80d91565367663e8d8f1a02365e1ca951c8ccb1c44353960288232d0c2088ab31b1e34043328c0f1b2234741e18d97076e346c6ccd4a32809365e6cb8d1b0f0651542ef4d9783ba342c6c88d1d1b1e3404a318cd90786314a6cac6cd243519966c88d1d0b26363c68085bb0bb61e0c68d866507be53a465546658b76364468e84111566271c8bd81f929fe062c3328c7d1ca632acaea86b69b270e6437c4411968610446e88d0a8823104468e8d918efa280250fc5b70a0f1e0c2ed44118822517468d44118b26104450f85bb181d10462c9946319b238e46c88d1309c222e442688b30d9a161c39f81c50b66211424384d91afe03640a684a70822141a6c8c5b7143d363e1ad8b429b1716043e8d5710fa2103a037c06f1c71361e28d8770802b03d400a417f86ae05fa6b6c3a90b264e2c6b683f29b03451ca7f86a29af3168c4974d758a8a168c439892e9ae313b40cf853c8ec71c7c38e84ba89631cfc25884b5102a230c3b14d6f8b0a377a6b6d6231386388a3a8c3030ea133de1cc940298c70e5c06092bd253531661db859f02de51ea62bcd0b0b02311682c840e97cb209c1f8479f8b4e16043cf8e38803b09941679177003a0a72587c5b92c2d29062dc878107ae1dc24e5c39713963b9251dc7c7228655ea518c515249e1442514c6a10a9d288e9aa88ca943f13642ec4a158b7a1db2508c783283e469c24e85de941b16442db85d71b921b9c24b93be940b1f1c8a1950722ce1d32500c5932879213e2c48153109d27b619e8f4a85130a2414c838e93cb1d6c2b085690ee245e434e49c3815e012400a49ada28e0dc40ef49a99c3a4bb4254496fa40651ca4b3c5910b760edc1f9938b293645ec0fc80af0029252e1da94c50dca46bc34584ba8a37193c8d786790a35251e38a8dec928b01dc8f1493d8cf2194425d4935a13a3ff408a8f82925f16042e548a9aa0e22a46d341478e860f8c0a348b189c2168c29545dd8b1e13642ee48ab8756534a440c8b12739065e0c68197066121f62d490c90b9121ee04692b31cf90b0e32982c3066a091200ac015229121b600a8cf690b30054b024839802a4d2a370c0150dc120be00a94328fd3005491747cd802a38d20d1c01503451f0e00a92d68cfb005433e47bd802a3c5a39dc0152ac91c6600a886c8e13005471346b7802a4b4a1c4c01507111a8e00a8e028d3b00546c94677802a4882332c0150f99198600a87188c6b0054a4c460d802a471a2f0c0152391031e00a80c68b8700546ea4567802a489229bc0152331146e00a86b6897700543064029802a00a2047c05d011e00da257c5bd0e261db221dc6311c4a4d842b993f70dde) (q (ReplayFast.packedGroup 6 0x3ccc0359077023e0134127863d0c2a198c44393491e6a424a048c08f1fba41dc08f84a3215e093c30a80e71d223a5401884651d560244444888705521f7c35881f3043609e413a937f096a424c03b9238811f039c7488e951e763e0c02e8465022e4d7c0474f3ba0ee048479d9093096a42cc163907725f642ea79dc04720ee04840358f3588da0282799c461214d3cb622d90a69e53118c8534f2388a2429a32ec4b5097e42740918ffc854f429c32e843f210a0a9c849847d025a3c8c8318667216618ec7948043204220a4415920d250612fc8198ffd058227b2794d31b264206f4819932309f24082791c63b049e413c02280a7264242dc81984f726450a9e21f8471213a0a9c831863d049e413c73b80a7215e00e485b42a78cce196485982a709723ff278cc63b249246544439021241a01b494190329e2f01cc03b84368447071c2de84e5251a088a789c3b72a9d1f86008800d0361186630c82190fc258ba787c3c30b4e56b2786c39723dd3c2e2de87130eee0f843b84ef58d8622cca6f4ebf87263afa458c54511610a260168288828f17040a34eeb805a4cba774c60f2529387e01693309ae3165c70f406d808601b24b3c5bf1ae1240e48189669dcf166cafd421d860e08720f7c5b503dd0e261be8388927701dc49d4bb585022ed24a3c77d128d3b863468f0c9dbf11c49664eb7805a3ada769c3c522b10c0e1cd83029d9b0e94abd4ec9a9fe4b02762c74129911c2698a87089d870f149ba4ebf877a45aa75dc39d2ac520662d68818850b0e4c1424eb587265282759c3a528993a860168f909d3316ac9e14e87805a4012714c02d26a10e2e2e092c6862f00b418b438987160e22708c4a3234d37762de824308221d8a6d2c5bd0ec61dc2360c2fb0d8131562698c549b0f1dec6c38ec498c30edc8ba869501c64f849b68ec093b71ddc9d949b78b02316c4cf85851622506c5c149af8a2e128c48b429387ae1dfc16b401585260054977499f8b0631820d6c20b035925361da869527a524c63a095c4925b0f841c749279d42271a47ec39711f924761d98ecc91db1a8485a48e185e257b2355d0790412082c39b920a841f1e141d58741041a083c3558e99071d1aae00d93b10c0e18041eb86ab07a2265c51e89c711c208c44ba48e184161a8487548d1804a4aa22add561136e0d6448e455387820196a6c8edc803723cc2a988d10036469c05d8903004a01941ca88e10036240c1f1855b13b5238600d91a70176240c1dd8da5226a2532032c3bb07de207489f806507763842032c8230f6e207445f83df07c63a1c4cf401b928223841068741003623b41ef820f03920e3c1da8065072223442c28931124e07543e38873081d249e2c2892d09a20ef42d2905e91db25042a988d111da10344b148ed8aa623441068209017603044d78113872e0f042d485eb07de044c9a6455391c2278200dc8e113c2265c1df88d100361d0401288e1021e265c47689270b0a0834104855318c602ec4d7c94d076a26ba476c10f2b82083410785a901d237bc6ee8fef1ffe0e441c788ed05d124ae2c283971d51006e08788e1004a181c300801b0042250408386ad25de24ac6cd917525a21ba4714492b821e004c01082e901ca24aa714c8e111a227844db8a09072e38a40a9961a91a300944684eb1872e586a51ad0590b99267e51a899f12ff134486249319262520c4bf497d872a1604754492d925a03044be4ea98786562a714c3c3077e267a012d4150049384679c89629257082c7ea94fb1255156e48183d50ab6278451e85a709a2240c1ed89c70b9a21e4413912c8ab7240c1ea89e112060edc2c08a0907b61b9c714855b0ab20eec1f889c7136e207c8ba82f12b9a262a4edc3df132d26be34a82a491db0fdc75488ed11e627844b185a912bb03ac70848ed877625744ed88ed1e2226bc1c994a8932723ac07491708aa70e5c1f7881d103e44fc3e381d50aa616144ae8993271e23b2754cea905ba0fdc1dd9135128227841cb83ef103a44fc4cb91d912c53aa616e83f7226a25044f083e3147a0e5c1dd91bf132d397e105820911a93976105820d041e39748328e5f26e53a8e1fe90648bdf1b2c36385ee8c3f0f0430f41ad86a606b2750c35312393a362a48dc69cfb39f448e4e358d8638d2427c4e1109d0ad634c82b49d0f4f1c4cb4e8189b2237273ec359004939b60e1881d103e20443e38273253539ae2c7922c9cb716eca064e4d8b06103a722cda907dd187e2d48df88633187c18c8fda9c87160c6d4431986323f52720d51307d938eea719539287d38de0c0852a9c6b0534b044e29841e08240b883229c4f169c3b34ddb818207426ecc583243536a64128843081d0c0618095cc92d70efc8f749178b3e36a2488c6a101e650ba475c5a9271d239e46193c691c30d6c48e445788ae4c42468c6070c0217e430592a8919f1e249ed476d8b76585a321c5bb239d041626a9258804b009448e40ad8c0e18043b881050ed900964678025146e177c3be92330c8602b44f0894125ba0e6446883ef103a44fc4b188d11e71190e321877d147a0094321878913c20e5c1e183ef103e1f1c8a18a371b4e536c46780bb0d0a23762c793d6919f02b44ba8643021e082c10488cf11ab1cdc33a48cf8026006c26a80a08ceb58ac7b9905d049a412a321c9750bbe) (ReplayFast.packedGroup 6 0x18dc0189062806f005c01b802f21560014842812d08e2429c78c9092802f41dc01b8005005e42ac00b906304a200e200bc037000a00bc8558017209e094c01cc2a71f05005e0029085005e42ac3098e93002e22bc85986371c52012c6f58fdc802f3a4c74b8017001a01d403e8ffd21264d3c01c8283007500e69a7822504520c3c2f885f3057209141378334806f0014842802f2156184c01b8f83006641dc01c8de6809b00bc14d90aa807300bc02690aa806f429c01b9063005e42ac045902120ee199c8598039212618ec0029085105220ac9069283097e40cc7fe81bb0f2d00e610d8037805e42ac00290850c7a00dc8279077014e39dc85b90af0072429a01bc02f2156093c01b888900b100de0029085007e00bc01b90aa80b300142bd9084806f46b414b401f80e6044400f40318cce42ca017c7372175001601790ab000a3e0c83b8091011900be02f8031212605ec827802f1076223c30a843f0c76197a017c0051f06017c23b909d214e10fc01890930c7600bc94184b720663ff4036812120ed00c60028f8313fa11b402f90aa800b00bc02c90ab000a4d64827400580b242ac00289792125001602c90ab000a0934018400580b242ac0028031a0c607cc0868ffc800b429c2288031213a126424b8fdd000a42ba018c03100b242ac853842b206612dc7fe8073006d0166033909d00ba418c02c9093096e3ff403a808120ed019e02f843f0932125c7ee90af02f6413c129800480bb017c20d802f00ba3894827405d80ba1ebc44782510c7a017c21f930c80bb0174128805f087e05ec033904e80b301f402c417b80b600ba040c02f00a23a4c04082531c52413a040c081115e42ca040c059212618ec02f843f005e014474990a71c52413c0409033250620d41014081841600bc028813f1c5e0cf46fd86b7097e3ff202cc05f087e3a4c234909d010242cc31b90771dd6413c1298031261a223c3d780591ffa0b041234081915e41da02fc02f00be016c827405f82f6418c0408f830402017c05490a6840335cc1a9929d212505ee0408f830062017c017850f216e184402e90a708ce49949bc40a988ce2c22040c02f254e06f403580711ffa424c83b8dfd0151017e017805b209e094c1278f830116418a02dc6311c49013631d817b212500ee1618080805f41dc02690ab20423a4c853803b1f06119c02f909302f600bc8278053250e3bac85b90630c22094495a402f809a42ac83b805f212605ec853803b1f06119c810861504a600bc95a9062805f0134855803b1f06094c30a907700be424c0bd9021214e119c01791ab206606fc584824700b611a416089350f6105ee31e863720c642cc03e88ae80bf0134855863b2042429c01d8f8308ce00bc83b8e931ae6413c0299287216e184427d889b26460944819906300f238a201dd0a702f6413c01d9093009a42ac31d805f0c2a49cc02690ab0c76011c83b928320664cf499084770242105484e403ba14e05ec8279021009a42ac83b804700be11b403880a1024e3f740908ffd0156028c30a803b04024cf4819813d00c20864127821ba396418a10cc97306a61e4494e888926f2418a02fc04720ee0134855843f089e1184849909d00e2017a0bdd0a720ee01348558219089e1184849817b2139086685390770436424c0bd846d0431086e83b8e77215e18c4023822b05fe08a4138804d2156183c810863b014e42dc27d854d2589086683b8e77008e18c41158ef326c2165425586ef2af1044608381f129ed023e234925c809b013483b407f912a2282026c04d1ffa188c03f8f8313fa11e49558110811b3ff44fe90930c4611e4047407f809a01fc7fe8623011a11d49558979022342cc25f9092811b3ff484e84b7011901fe0268ffd00fe40cc03d9093021b02a43118475011f4aac040c4bf216501fe0268081030206fc04090a7011e413c086906300fe0934325846b1612391c231909c821b3ff4326807d1c8e424c054c4b72139023e0068081214e3ff490e8fdd0222023c03f853f086e193452c8e470261023e90e8ebd0c9611ac7239361087647ea026d021009a0034035807700ea3e0c8499063005e023c8279077267655b48538f1708a2086c41a8644809b429c74b8e93009a413c15f90931c3e418c029902104323e0c017845120ee487499d956d1fba09c4146828304361eac3d487ad0f6a48348f28645086e09d484e8117096a42cc06182c7015204340f887e884eb049423a84dd26c2171496d421b80ba3a4c044810f058a3a1a10cc05308f24fa44fe909308f2188c32e92ab21650136026906303e747f483b404da0ee02447c1824d03e6424c235937b08de42cc84e804d023e3f7430c887f215d07ce83b80911f0600dc84e84991fba3c8c1268005092e42ba01bd07701223e0c126804d089a043c08f8037096a3f743d590b30fbe0b1c9808219215d023e83b80911f060934018807300ee40cc849842b214d023615f9092809b41dc04790ab01223e0c12680311e5201740469077011e42ac0488f83049a013423590931e521ac49478069015e0aa425a8fdd2166001498090ae809b023c855907701223e0c1268f29006201743118e931d2e2a2c4b881171fba013405784a1084a00a424984e90afa1e4c44e9093251e02363d4808c812301ac0909316811f023c7ee80911f06)))) (q (q (ReplayFast.packedGroup 6 0x7142008407080a161c431884d09fe1b344dc46198c32287231dc91f0c760f042c5873d038a101c20285b30abe1f6c3e781ed1b4e039c05d864509b6027409846458b16071420384050e7a16cc2af83c10fb63ce447a463b89aa48cc4f141058b26041231bc403080a130c07588f48c6b4e4442346198802100c845907f08d2496a309c91f0c2628e42d781c5080e100c202873d10c61e8429581870c2b0d4c4e446138c2628e42c58587141637444a146139472078c2c384010806422c83f846908da425c7bf8613083223a2309c117022a3f649588ff68a0b10040f286c30a0a05349d589428c234ed4431460f8d860792284c5bf27b9141628285550a11183607680eb17fd182eaa586f524c108d61e1873f04b60e5411a46078dce26bc78946018ab6155c72445f9880a101c40a45e38b2a4da48aa814d117653d496a44e78b2a1b9cb0985112a22139c34481f28bc30e6478294de8b87069c97b80b88af716ec0d181f886cf0d9c13b922a8ab70f342688a288aa70efc82f454d872a3aa221dc3d70756166c21d45378fc24cf228dd1750f1513de093826b017112fe1d981de8977099416c44b781fa0b4a250c77f1ca111d63be8eec88af2cc4571815316a900fe313867b03e5004e009803e8077004c01d4033802600ca21dc0131b0d10ae0098da4882b004c6ee401580260052209c0131385065e009819687f7004c49e43f780261d8a1fac0130a350f46009894a86cb004c41b433d80263602198c0131ad9069e00981a68653004c1984321802621b2162c01310b10b0e0098838857f004c37042b980261f320d1c01303450abe00987c2854f004c33e429b80261ef214bc0130e750a3e009871884f3004c384427580261ada137c0131d89091600986a2844b004c34e421b8026198210cc0130c69083e009860c841b004c2f040c78026031a105c0130b850826009853683e7004c25d4029802600a20d6c289045102b62c785d90ada374406c94091d01004e4ba80130d55029e0ec81db06e215840fc40918d4217da045c3931d5101d63898f2080bb135c09c40258b264962009c0ad00ba004c012897505be265c30386010d5a01d404886a11ca228f202ec013004a0b842fc860700ba1a5c4c582df132e18043568209025a0484093808b014e02b40d684b9225609ec86941ada02209ec80140ad87fa0092053c013024e048401280a71fa236d46d983fb07ee45e2053c6070c02004c01282df0d5a265c170898b0bf2017434b812d0242049c04580f30972258c7f28dcf1b9a0f541fd91788117082c1049047011609ec7e78fe3055e3f82045d12921be0abc807405d841e009630386010bf2182c02e88d113c2022c0128997077e029a012c08b0b4a01744f086070c02082c10689750432009416c86a9014e0f049778962814f25042c283970b4a586c1f7905f029a207c26584cd0f8e27cc0ea80bb2ace156c504402592820e5c1dd83e107be0fbc51e881d103e209489f88bf0f8e210c012941081170174a2e801280bb022c39b80ad145a022c51b89e100ba25042c185a507321ccc1f8881f104a589c3e388431412074c2e6814d099a3b1c4f9405d815a28b44ba821903e628dc4f080130c0e17e4105820925de44d402e8feb12c61a5c4c5812d024e008cb1084b7014e39e2056c08b0efa07ca045c6070c0217e4305808b1cfa4aa2045c9e103e618042fc8975011606b43378a370732004c2d285831d4e417c34284cb0436250406c859d2c4212ac23c856d012202b20d6c3bb077a06b44e3421b8b060e641f7921b2c36589c361814d043507ce4ba89e1146e0e6430085f9147a0f0c2d88e7d145a1e2c2c181f31282586c1f7808b24360534b13866f0d86086e7638a0883e739f43c58a2d2b4e25d451b89e1002644d417281f312c6008c10c90b509723ffa10cc01304160824090820391aa2682100c3b713b507ce105820d01fa3bda0d6d1db0e2a53bc0d6417b8726154a088c37f0ae21dca086cfb31bae449c22f8fbe814f18041944025804a181c30085f90c16258c9548941147a44bc2ad91311ade148c504814d1ae2286a045c20b0412022a048c20904160236397805e81174144856824f20c9020687190cb049a3f0a03ac20b041243ac869824d1f95017e7428f8f2186094486840218b5237ba00dc58327aa38e2009c01b146e004c1d283a3128244d44c54013802639f4516401380ea278400981c7075200841fa917880430ff474e401380ea278400d8a370b0623cc10682091282020400982db12ea265c01080bb054a1a1472e874f046222cc4e3913f07a223ac02f89628043369c3e587b712fd004e4a088f300260084072898b018236e46dd917907ee3f7a040c07507f2278203ac01b146e160c4798e45077a249a033c36507d5017e1fe820b002607248bc856f1db23adc0fc824d264236c202ec20b0412397c4d04059a63a0fba026c3df126100fe3e6803a807b41bc39b9078807716642f0914480734a74ac640338f0a0eac33e40318b361d7a017c21f105d005e09e80610f19001601790ab000a421479680311f0600148428033009a005a01bc8db03f1005e00b802f0bc642aa018d077002e0014842802f2156184c01b909d0062198c22b8e8b111200f401f8fdd235a4084827828f08260c8485b84f7214d00c601790ab0c7a) (ReplayFast.packedGroup 6 0x5da355c5c90b4610042038a0b0b02172c79588728b93506c48f45c3907a17220cec66307b616640fa9147033a15b40d385c30a5d198e07c948486d7168c20384031eca1aac3d0836928c10d8620384050b960dac438836306c2211232fc407080a39ec985465d87863bfc322c825108613442e746378d8645d21b5c407080a47bc1b4836b26150506ae583d50752071ca0f8e4b05760b9c1c7814104e9185626092ee8c1f160c2e5452f841a4a62282c78b02ed13162b685c2898303e43da4495880e100c7b291a91af10d2e0828a2e83ff49d48d3945908264bba082c85b092a0d2c42687cb020a10140ff89fb129219741d48d9f11f603ac75689cf069e24920ffc1ff109a14143e541ff892a0d2c3e181ff020a216c2a389fb140224ca24ac7cb03fe13c424a81050a5e27bc260835b0e31130629784c503fe162420084070cbe1302262c7cb03fe12540a9891906aa26aa260c4c10a5e12543e5834b144e2cf434c884d107e100c20284c50b66039c977895a898314bc24a87cb0696289c9f18a21167a1a640e1884d03fe101c20184051bea20fc260452f869614bc30a8637124a1f2c1a5852f0c2a18dc2d7860f030e0d3c4e7460f83fe16240e187cb0802101c201852b0cc6214c39e884b1486183c27f46378b5e07fc2c481c30f961004203840327c6290437d85290d56214c39e884b124614041aa8153137518563e581ff020a151c4fd891306aa251c4d28e71138114be3e581050a5e0d6c489452f83fe0d2c42687cb0a8e14bc42687cb03fe100c2028e230c8a588a297c96d0a0b2cf44208a4086971f2c0ff8401080e1cfc42d85ad0a0a070c2c48615109218dc297854710721aac28081810e06054cb1189510696253a297c5ad0e7e17e442987cb020a2554b1181810a5e27049e789128c6f216c2d6873f03fe14142c481c30bf21f4c3e581050c6e244c76e834f138118de282885b03fe16240e186151092073c3e58401080e151c41c8501030e0d6c423450590b616b439f87c3109a1f2c282885910ae07142fc9233107e136431b4857820a24cc3e584051252217c7118df110ae039c46b87a31d3121662c7850510b616b43e581ff020a0cc443189550a8e216448048638f96163c973814d2846141442d884d03fe04142008407038a185442485010a8e18d4472485f8f9607fc0828407080624cc49485471c6e588a282c85b0b5a21343e58403080a141442491b50986039c711894312ca508c31b450590b6217c0ff85870f96141451c485f83fe161c3e181050a8e177c4fc94571265216e24a8a1c90b31f2c0ff8401080e100c973814d069e140442488510c2a14a40e2870312a1213626592330f95211e3e581ff11fe242c0a9834b1211210634c86fb108119160c080e71aed185620384050e7e16b442241ff908e185432289e903fe275a423c6451416211c1ad8924908f16e49d34841880e100c20285ab0982522429446ab880e100c35546458f9621043c486450b760cc49ce89368c8b210432289571252308c4804645a466132c1e7864509b223d2420c7cb06b61f2c48a87892bb24e742dd89010bbe132c42393db1082162c47c4847879e043c420858b0dc121060e189010e7e101c20285b5102a1f4cab888d290771e0c70348398e7e16b43314837a84623a231bc5b30c6d18d62038403080a191407585b306d618d241ad43f105f12e4a7144958c2a12544f1482b8f1228623e6c9650f9a23d23f4c48b03e512563c484948fbf541c2c592f2892b16dc20090870bb612542ef47cd879e19123e5c61513c51f0e30a878913c5198e20384030cc5088e3a1822287174bbc9bd838a8f7b4c5477189148447088ca3447b581ea08346bf47b1884641ea3d7d1430f8e541c71a91548f5b16dc936473b841e00a421185128deb1bd48ba46158e76185448f40adabaa02b230ac6150bbb16e43be85dc8c2b163c26c9259245a28fc50e896528fa18523d4c5af0f2f061c76e888d0a551e4e26c922c8c7718ec3c6c5231bed1d8e000857c8ebf1e0c6cd473b820a27d447a858f123e507451f84cf07861cec32289648e7704144fa84cf080a16ec8a989c91c9226641ef8da3290e039c50e8e99108237ca38cc9150a8e2462384c1c50c251b8632289688ccf1cfc20384050ccd141e2c885068d7710042038e390d9a485a35bd2570a761c5c92e464581d61912355c5f926d51aa69a385008d471cfc20384050b5a4edc6f9410589aa041473589648bc710642f186c31da2584c34286bb23cd1a760a6867d8176559a333d3c70b624eda331c5f910a614aa330c6c30e9e1a14768465f9096140232ec96d06622522322c403080a16cc8ee81ec820b04143c18a448a5f101c20187030a5d18ee0e28407080a157c3ed81ea8c330f046fc45518b261762082c4d52466278c0828a4482ab163c8e74105947204142db85b307320714203840502aa37d46738a0a82ab207ca5541058efa28e40828619143a10fc2e28009000618ec2c3855110b6217c3dd888f02aa191448f8a0b02d2250a322c43f080217a42f38403202e4054235865f203918ee2d783c10e7a07142038405102a230c3e981eb1dba148ca088615124918661cc873d038a101c202858b143a16bc309c8451e35041651c891f0c2618ec30c894328c604142d98644820b04144ff46458e7a)) (q (ReplayFast.packedGroup 6 0xd84316883d122d1b5e0cc91a70c77033406f80288c271dac1fa45c9814e172451c450f8832135cb0984a6814f029c48f438b924a245414983698a8a2462083c38b0a71029e00a80a7020e143c1b48a13262a184c4de4369820e282c083850f0a8a0da498a89ab0c2738e45f288bc86d3041c28785831b4216941cc83e70e7a101c2028645262a253c71c88b306d22112287c1650a1e368430985a90526254a309cda10b061cf420384050526275c4a99135262a07144c089a3108a0e8c36688b30e99143e1ad89e88447289c2a28a12820f308c4f181dd0722160c39e8407080a041c0e285a90c25041e0ee8371020e521c111896c820f16940b48583020e07741b894692baa033420c850f12b6289c2e082af03f1143e2a489f4820f1cf42008407080a39a428b88451de9029e00a80a7020d0dae50e854514150c1e0ee946906e60dc406880c506d5041e50e85490a8a143c08387b50e12247a083ca1d0a8a152428786d70f7a44d42c184010786041c734863b08320c1c489463b880239a47098e57080639bc1e18007000627ac4c289a708d611b410994531bb23a0c43d8d82860f44d42008e691c26395c0b484191c1a2694183921a820f041c47a450f8e7a160c2d38a1d0c76152420086e10a1e255406c841911b239a4083463b880e10140e293b70c751ed68d292e113ae05a44874709819a037c157870902cb0d6c0b24709984607740b489d306e253f4a9a46d79b3e0dc406c84c5122a244c26084d70dae479a262cd7f01b2167426246e18a1e51a448044c5abaa0564262463b879e18ea287c95b0a8a255a0b2c9d90a8a275a083c5a70b061cf42038405108a21c472640a7923e169c2c1873d080e101405381dd28d24ef41b883910d86521c3a688b31176211442181c501b2393446c40a7923e169c5058165032a521ca4680a706e20eec1ef83590a1e01dc08380af03be158c92b86fb0eca230c4649143108638e472688de8a1f169c2038403080a14fc37d8765118639bc6fa416582ca0d642d385830e7a1b8443888b30b9a38e428741658b4e160c0b3870902c91b8620384050dc105961b485a70b061cf42038405108a05920b3c16702b650e40d38199012606fa1b4c369038a253c62989528e131cf4203840506aa0594370c845038a25920b2c8b31c7226e2053c0a7291a05940ac860e8cbf13342e64645880e1014384438189861732059c5bf09ca16640e381f7228e26b410c83810165130e4178766802b130c1a586450029029e0ca9487291a029c1bd837101f20fcc7f481a68c8b1cfc2c185a70cbd005600a891e8a1f134446f436180a2143ca038f12802b00544a184c306960d842d3873f107e19142c087b50f860534a2c89691c1e279a322c943098600541a583610b4e20fc41c8a0f13ae191437089568c8b250c1a584c3106e0f3c752436189860d2c2d38943002a20fc32294591072283c2c0836090734ef439990a88c8b169c0a6816702d21ed44d383930c8a20e45074645878619141f747b58802101c3da483f8802101c5109459283605343da89fe907b128c7894839a8ba23a2370c5bf11260f548d394590d53104c0fc44c3928600542618a3f0dc21aa23e1c407080a07142d4930a8dc328e40828a2f0b0616941b0403b834a194415c848d00751aee4218e4c8987170c26146ab8e82139437395912055130e51f8a1d1c2a507c70884c28d53287414989e28c4f27fc4eb843b8b7a10ea308c7850eee27a22e1c777147d130e36c86270802100c25783fb2219005600a894286d74f3430782af03e9005648f81050b3a130c6e880d922ba077c8d38d7f2baa0dc40ac84c5002a257c51985ab140626c40e28610802b05342e1836b002913160ef83710c1e07d44d68191098a0aba307c0f901ea00a21b5c40712ae08cc4a7401592d2283c00a858114861cfc1b5870306a627322e1c5a3029a07143078a0f1cfe1aa2261c91f0d5620f42d185c30986183e0e2883e8987170c0f184c3184620f447c89e70782134437045c3898620f42e1896911f20774aea946906e603349e682af24ea1f2c2688a430c0226722e1c4c3184620f42d1850112a60e642e1450182d20774aea8838898720f42d188410986140447493150f86237a280c83d0b462104261859d0a02255c98a91352baa269c4c2839f0b86275c97391a302b2033415792750f96284c72989908b87160c39e8407080a4c2c1b491ee8a0320f42d188410986168c2ce9135262a170c2c185011cf61842280c401080e268c973814d0a02134495f45c38b061cf420384050c1e1aec985887912f60da44138de8898725a450788f9262a160489a89bb131a0e6c2e189cd09864cfc4f344c3abaa16042ce8401080e100c20292e7234605340668501055e134442492e5236a039c26145c38b02100c202948f01ce13442e184c2908320f44208a388f2f101c2018796908f525c4384841838a168c41fc405080e1cf42c1881510e6183a41ec10511de28cc2d5883d12be071441f8a030c224c544d8483f820a308c8e689dd1b2e262241ec105262a57544d887c3140605a40ee8839a8d20dcc06693cd055e00a41b894b703e91f2e1ef827503e91f0e2c386ba8c231cf42008407080a161c36686108d53100420384050b021aa23dac5810a02212c90846ab820a1aac51747198eee) (q (ReplayFast.packedGroup 6 0x1036721919c880f0e64010411382261032202c77f275d100e8c0887285f745dc14e801d05f60a220bfc77f02fd10062c8883a87eb22fca68438b87be368c0fc818b04e901262c9938b07e601241ed857b015e45ea1c3c3d71c010d8e3c18a24868b567c6cd4145828a0d121afd45902b2469ca4d83558f960334157434b87860e548df434580f206c2193c64f250236aa158c3c12b2a4762137c1091ffd08e61e7873f038a44fc45f83271021088e2da83cf07260fbc40e88bf0ece44fca7184b900450626001839d07de207c3e3858b243633dc6d395070ce202acab985ee82cb44fc0abc8bf0985045640487f9077a0ac2053c41d292500562ca832908464b52004c6550689000e08a891f0006368400a86fb00120d2c50e8a0b0a8a125200ac009000600541a585850386101c2028db70eee28e439e83a50dc2029a004c00914720c8400140098696169400a83a50e7a0d2c2c281c3080e1014422862d0f8a21c4459814d1b4e17348aa874f0176001e26586c30d0a5002001c965002a0d2c2c28007069616a400a85850386101c202800900061cf41d280a78abe205c2fc87cf117621cc8aa885d14150026004873d0007000c51c400980060d2c2d480150b0a070c2038405102e22ec05380090d86455451c40a7802a070c1a585a90b0a1014203855f0f9e000c0a6862d2bf226ec0b68922801300540018009072e0e741d289e713760d5449140098a2e00540e18405080e0d2c2c285a9102e22ec00180090d0a536c20c92af13f213942a48a20801300541a585850b52101420381c30abe1f3c0ea80bb2af217e443985cd099647ea001c0a7000613942cb8009022a16f40ab94a502ca1d6c36f8189142a380c137418987ea0fec29c41658b7a0dc41bb8773293e10aa0abc5bd09ca165c3a08757235e1bc41b88377085652743b941158c8a28fa004c6450b85000e00a800302ae00241cb811482af000c1e081148013000c08a834b0b5200542c281c3080e10141f6881d103e21143e381d30006002432287770e66284c27d8e8e822b19143084009869600542c280079cfe1f0a001c34b002a16140018e9b0f85000e20190950802421c1a585a9002a16140e18e9b0bf221cc2e684cb080a101c2af87db014e078c0b2846d000e000c1af8397073a07b44f180e71f0a04540048157026e4ec41aa82e104710026322838b0695000e1a585a9002a16140e18e9b080a101c2af8827295600541a585850b52101420381c31d36157c3e781d501760594236843f0bf221cc2e684cb0fb6029c28e8003069616a400a858503863a6c2fc88730b9a029c7a881568007043c001400782ca11b421f834b0b5200542c281c31d3617e443985cd09961014203855f0f9e209c3ed80a70a3a0e84a39929b017652ac0ab800382620d2c2d48009000e000c07381ed03d23e141e381890111055e0ab829311c5059600a834b0b0a16a4202840703863a6c2af8827014e366c0b283a129561474322834b0446152c3138a12844719144fd843b13a505961a589850a96260a0abc6450c6a23ea053c15706c6088c3bb8e9b070e0d2c2d480150b0a070c20384050abe209ca55834b02ae0d8c0b280a6870f055c1a58363014e00541cb816484471914111834a86c70d2c2d48645002a16140e18407080a57641b1855f104e1f3c1c3959713d10e1e3738597002a0d2c2c2877713b637241b8839103a6053428b85150c5215ac3b887730cf208921b1c645147e1ddc74d41578696191400a85850f861c340ab84f1002a0d2c2c287c30b52172c43888510e9219142f684070bd2179c20187971eca1c1c453889f0d9e0e1a0abc015069616143e183630b52172c43987c703a6212c43888510e9219142f684070bd2100c3da87971eca1c1c45387bb113e055cab086a31425055e00a834b0b0a17b420080090006101c2f381570da213fa3dac6450e1b289c351c7771e8918d600a834b0b0a070c26886348c8b19141ad891e8c8b1914351890e8ccf1bbca9546458cce1c344b2834b002a161439f85a7072e1912386c34b0b4e00542c28407080a51b443985cd0fa6230c41a89528ccf00541a58407080a51b440f866703261ed462b8ee5002a0d2c2c281c30e191ed61a580150b0a101c202946d10e61a8c20788e28d470d2c00a8407080a51b440f8ee48ccf0d2c00a8585080e1014a368873103e199c2078ee511c5199e4e4834b002a16140e186670d461ed44c78eef13b11ed600a834b0792101c202946d103e483a386c667131d1c262cd93b88dc316941a54345a3860d1403b8d8c8d531c5c38681f28cf705346b8462d802a070c20384050fbd17261d5877b0eb514261cb806484df1d0c3b9811106e209bc2be867b235d104e0ca8e1a86d70f542df86a9112507861d980d703c1075e26b95668167075c0b780b30826091403b8508820b16fc10c81fc802b041400a8a2e86d31bbc92f43618df655f200ac943002a247a053c3691229005600a85c906d6029c2e48709147218b41b0810f020a100426884dd20f918b605386e10e1228e431684d1021e1f32316d459032a469ca4d948d02b202bc014842f283218b2384c0a71472517447a46e1947e029c3848a38895f1ddc25786510dc11c263bb91a7283e128c20090868dc30edc3bb82a68c5b507c2008403234e128c83d4361876e) (ReplayFast.packedGroup 6 0x234e1e18f39183d216e6ad85810a9647a4610424389a2090a275c7d11829090e2e2913508ae137484f878b0e2616f447d88d304861a9c47c885b0ac615cc27584ed033221b4255922901c2159a47dc5c509ba23d484b485b8a7e4b2c72c885a91f314f429c8199259523d62e2960e835304240d448d38b8a13744694219891a0864479d5e510cf1c5c43348ef9a6233a4ab08bc491d7054c4e548e99a422eecab08cde8d6f137484b4691832a16fc35b445789a2171426e85bf226a115c348909e88af115c6cd84d10b8a137484b8457115213442e284dd039252548ba851b0db2259c17e88e9009b099402648e98d5e426c1c6854b1ab61a8466248a98eee381222bc4d10b8a137489a84570f16427a22bcda1115205e480c8457212e152c5ae48e59b961732471c81d0555236e46d8ac88d23238c20981950d221e2a471c4e5020e1e2c4718691876a1a42083c713020d238e3c592d10b2e28c246fca6b2ac22aa246dca75155e460c56a48d9a3062b4246bc8d711b211146be48d9a11a117c7bd48d7a0f642042298f788e4b072c744451b8e261c9428d48d5808e01440df449b893615f2469c2eb20d523465308a7714fe460c54245678ace033c01446218c42295a457d361280e0a92454c4d316ad229e13482a291471d0c132892c914303cc7e9461f94ba291c1cc861e913b16a48b0489b89a206a63068ff4834306a40d08028912f0f0c82d488f8786169c8f74381a27e22fc42183809117221c44548898786169c1cc8df8910f232c413940490b30ef442c487f8b8a225a43dc563268521b6349868d03e5159e2b380288cdb19ac33681f28d235794348902a90d3527c770486789ca0ae43548865884258322b3c567240d1a46348868b0d51218e71c8d2c90bf472c9bd918890bb0e4c6c2483d833220f242dc071037d211e2d488470b9921662d291ee90af0df4a7f856690a716fc1ef914703f2067c13a484d8e523852424c4e50b2a36ba420c0710a7d20f60c7802880df01bc56947f58ace0e3a257c713095e14fa25fc06f16b902ce1d98599097e02cc1f947a78b521e9c47547df8282366c1aa47db96c61e761ad821682830d543c28216827f526c2cf92e70e821e14aec8de30282572409f92e4842f085c1aa8acb1a6a1f6c61683c10f3a44fc40e83c10f06366c6f48c968fb7085c2008354847b08f48be46d587be240a351c6e50449170e11296028aa70e548f74217842e357a13ec7f507260efc12d827d2b99085e5658553042e34d45e984d10b0a0e5c3ef42179596154c6b28d3507861f6c64b8de90b86207489f835516c60d7c3ce4215842a085c35145c395961b542a9c83d1596154c69a8bd3109221042e1484997a6044c616482f8eee47dc6db9589105d21061aa883f8eee1b948fb882f1b6d154e56584d1107a34d45e983970b0a154a41ecacb09a20d54565883903fe30b466495dd132520e61db87771c2a562415386d910710f463bb86e507a2531441cc29b0e22580a41bc3c30b0a318a417c70b0535205e05d95f48fb731841aa47cd8782528a3dacae712562d9a3cac6910d1607ca36accc9092a3592031c8790726018a368c6831bed18d67818e4c81970f7c13283b301ba00dc3e58275055e032c8a340378316056401b4611873a07521aac3551ac517be342946e86ab2d8c1ad8b6306aa17bca248d3507322b2c3da858f073216ec1ef93cf228e48b40aa86d501ce132c1f788230f6e046c6a3808718b917e61b893628bdf17bc69a8611103a22fc3b98cc88bdf0d5469a839915961df44a385f907de207489f858f1c0e1e721aac7cd159634d4368835518560f041cc94a886ab1b4469a863516c62b2c3ed8d610786285c1cc82a90e7a3c44a028cf1103a207c2d888bf0f8e450c3b38e390d3e1a6c6a8835517a2070c2c58c631b4e541c8aa80bd060a17bc3ca881086ab0774a348373279a57541aa47db8fb60ef41a98d108fb71f6c5e8858b1e2233c41cc83ef243633dc8c1881f0d861a146a887c71b4e541c05d814d2b851f6eaea82c48da31b4469a87db15951fb63e5856b02b24b8a368c6d11a6a2b2c2c1839909a21f7e7548d648da32d8c69a85c122a61b441de8d128fb730b426880228da31f6c56546359abe34d45b1863515961f7c3688aca8bd30f0c2f447df9c861842368c5c122a61f6c2fcc3bf0bf103761d980dc8c6b2b2c1cc86350da11f6e1cc86d19c860fba351c6a30da1098e3518262870b0e1477447cf8fda1b82146c6852b690a0e141828d071d1f361ad8b628f871ab479047bd878236623dac7b507de1ef440e46d587860ef468b46cf8c2e1b5445186ce8f7b44fc3da879c8f77052c01447b587860f04618479d9e7230b23ccc6870f2f22543704791a78e2f5a3b9d3c71ac9005e1d682eb0545000e00180168bdf000c2f7470d800622a2383c0032ae5002e001800a8e0b000c3ce46e180062192368c00310d11b3e00188668d47000c3cc466180061e42322c0030e0918d61e083bf17f518b68ec8cb48c4f163c26a93f080930ebc0244611a33a501466545f9877a329a2f6d0591c99154e66485a50aa517a61df8cca8bcf09d4a9e45c3a906325a2afd38322ca06c2197c2f1065d13fe4398e4c898702ecada44b9a7f63064ade82fc892b1344300407fa52a01fc36a443b8cc21d32215c5831e3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd441ab82c326c6215c05b91c11cce0c3c24d82a2807b005c1ad8017007a0d44aac8fc908e63e6c054810300e25062163c2c717fd00f600b86010f0a0d447e48893007a187a2adcb030ab62c4a239c893002d02a600b87851126187c05484730a7e1cac319447388e618ce3068fea8c3f134430f44eb8aee0c3a054c01706b6005c27583d305b60d5c13283a70b8a029428d83510e5a1cdc31984dd238202a401e82cd2aa102a662a90971efa02a484c463384ca07242df830f10be14e228dd057110a194c1a8872d010b0214a5844eb802e13ac28d86328d1b1f4c89f87c7228621c4b1246338b8a137430080a509d6005c8e080e1019e0b0c084461f933e2f9c3d38c4689fb371485284fd20fd13ae2e284dd002e13ac707889a89d7171405284eb0c030ff400b451b9c1e0422275c4dd0da50e163368482853b0a8c315829c861f15d4ad8838e858f125461d42c190aa5582152c39f073a2f0a10cc46708b63eaa05ec309100e21e200bc0bd002e041e1ac8b4e803f03ac0768bf8802f02f485e801f043251ac05e86dd002e0a9408382c10d1a1a4c43686a9085a14fc1ac8181148e29744448a5e85831b7485882c10d320d64acc8a4714ba297c1e088870ecd0b0621f8271216a3b84336838521590a9605e86dd0432007c1328017075a16fc1ef8853290e451c083821f01c20a9414e84eb0d1a21b416382c10cda10b432d4219843202f42e290bd0f1508663a1801f017a0f849c185bd002e1b74952871305360d64376822104ca0eb434982a522760384163856704861cdc1f88633104a4ffc3988f66820f171439895aa803f02f41ac801f017a42f489a80170b8a1e2c0838109149a3ffa083d0a90d5e3b8485e86dd292a041c65784eb27fe297433683990e721b0c7208a70803f02f41ac80bd0e2616f400f84e5020e1bbc70d824304324aba00fc7130b7a1d0c05e90bd0dba005c28d801f02120c3c0c0861e861f21eca3c853f0a7a1c94217842d0ace21b4070841d28dd007e05e85bd0e860eb40e4949525de0f8c93a801f26c60bac1c183ad061e0a7228dc0170b8a4ffc39886b689d71b7437d87170e2613ac52f888b14b913ae3ca8daa898f428483f8e9f2115107e37b88648487139429c807b24d9005e00b8243017a1bbc27285c510924abc85e84c70a361e2c2de8e1b0a7201ec10cc34d23a1041e2df81c90dde1394a9592af0b2a583443780010a1621a410c4017817a090cad185c5002e13ac1ef85bf09ca1d0c977938304ea041c20f9332802f02f412195a30b8a005c275c78b098f02f437785c52a56122626895aa802f0d342df81c909ca0eb43a184131c361c4c97783e31e4214e4328801f26c64a041c18016857f0f0c1de8c12848702f489a90bd179a31120d4c59b057d02f605e8abd017a06a412184890e36568c5684489a26a02f45384243a26a02f412184c7091229c4afe8ac702a6385c275448991a212241c98a6f14e638e477c88bc898f131c4549135017a090c53895fd158e054c275c9cb15a5131e89a80bd048629c4244c8d9158d090e55680bd835202f435987210b0a103c43987c72bf20534a9b40bd8d66122489a80bd0b4a13442638585081e21c4439913f236a1f1cab0824309d603aca928d31264e33fc2de818108ad131e2d284d1177a2dcc2c080eb0fa2103c44e9327178a21c41e381810b7a46d422b8bae817b44d424486b30b4a13441388721038616141ce840f10e221cc8da87c7228657e4ab081d513aa2d2c05e84c7099223bc69786010e9a1b1c36583050f9e0d4c67f47cf8e7e0f2471588110d361a7c3e74721a26a12245e046b3891233922bfc29b0829115e390845729b9122626881a9226a12242bf86b30b0a044c207887310f21f1c41391312ac221740a6953715f20d4c605471baa5620c4a9b46b38d660ed438d858117961a54815471ba3d22de2359c6410b062f72320c5a5146915fe2bf8585188915fe2df81c9035244d4320857f0b020d1c1da86ab17950d1e2bf85bf03922f34272952b10d2219c1a382b88c8312242078879104e2174a4a8bb4891344d4244864102263012320cb7123d2160c2c08bab2b462e92244c489099356a46cd448991fe16142078871236a169424484c719f2581c67d44c7a5de039c38d44898b0a103c43c8827072e52542448d8519b512262c2840f10e6450c43891b50b4a537cae986172c0e241c59c851d0ec21c4c9778f21000a039c34c86b3098e132424486410c8923fe89a8ba88e3706543898f2108af14fc34c8427099106a689a81a92bfa115c55c8aa914d613342d285cd10e61f1cab08abb073a568c55f85951475115e0d48731226a06a422b95fd0b52173443c88270e36234e1c994aa8e37565c5334457a26a06a455684572bfa16942e6887310f21f1c413913110ba1c6c523835314f11c6e42e87c72ac2234c272871b14a2104c7728ab691a718841a98ab088af57f45338a610b4a173443c882710ba57fa121cc15180655845b941a98486568c26882430b8a115c0d4485b8b0616145e141a989ca137484f878b0b7a1c4c70d853900f64b2c95281a884871344121913508ae171426e909f212e1ddc42d91192aae234c474c5850b022ef2469c5cd09d621cc2a587c711d1216e42d88d311f716142c08bca91a7169c2e68871227e234c2a591e91849) (ReplayFast.packedGroup 6 0x38e40c48d571ba22da20c4cce307260fbc40e88bf227e207c39e8b770c1235a46198bd92ade55346fb943f00c218fc0c447e98d0a4ea23d6c9c5186630341c983eb103a44fc6298c0d1aae1fa43d68e1a8fd330cc6af877582f634623b7c4a923f610843f4445588aa3e2c86682512181184e10c86128e3b0dcc0a541b5802200340da46f1824a4bba1fcd27507c607243a183fd07f24bbc6db91f703570b2c0d546df82424bba22ac455049e094c7cb4455a1ca09347e2421988aa0864466445588aa11842318fae8d573ef488d844f1f69184e7d68fba8133003ca704095813202540144273899209ca2b4c11f25dd04462b485710c260442351c39b04b624622a1ce130a850be617c815d27dd15fe98f8e3e882b0964167427384e657a469b427b89ca09ec2de84150afe1c7436f83028aab135c768452b8b36221a15ac5550a5509ce64d82b50de227141398c3307be34646b4839516d2521c4768d5e87d316fc355427399361bc44e28d1916d251745ec8d690d4607141e1839505e223846af83e9103e1f1cab08d571ae2053413946f188220ad615a8d69199a0d2c64d42b59936333415a82b118660efc1ca86f1103a0faa38bcdb723ee1c2c6e0855929e51bc668c8ccd0ff220243bb8716856b326c66682b50d4f0d2c6b442b5999a326c12d82b4895b384ca1684ac8bf7027426b81308ab31ddc112d58913b61b9c6e4837306e21dd4344822503e61dbc3238738861b12a42558423091a00a2181d52b11f109ee378886484e7200c3e381d303a20c24186855904f609cc18145c3860a5732208c3e10eee56242e182a706e617ec14d841103e517ee3bb86d90ee9170e2fd86a70b8506a634781a88c27184c3b8404f876e167ca12804e911b22340f342f78d22523216ac38305ee0b5248cc6a11031226e16e8265113523b61e195f090d31abc47643f587ea21a248bc3972b41226e79283df11350f761ee95b68d4b024c014420787c21ddc10342458eee0ed40e48244856b1ddcac191ff056a30ca351c35919e90f4689f881d2b2d081e1e8856128ca1dc435286a2840b08141038810922b16dc41540ed81da03ac578491381d6079a487c39f074a2b72485cdf3227a079a429c4e50b1a16ec0fd8da301fe214c10694bf0a5d242612d914a8ed31a84178876890ab163428a42ab8556207442a881e920f0e9450249058d0a0cfa481c30510210a2e1df82f1051610f211ac2f10469240689c941091ff0b748bb48d9a3b22bea468cedd16c52336889912508ba3ef241fc4292791203e5708b4b02a62cba386c4850c9611fa09ec13d0e191eb62d994d6867b0ecc19e46e58efa51aa369c71308e91b3e0c087ac8d1751f45b1460b901e0aca19bc6710d9d0c9e1358028848b20fc1f191f71b6e49d41938dc106824fea0d3d1f71b6e193c2e083ab0e820f540e494ef0d161a8c41f928104d24fec3ac95bf1831068e6e18336833b10a467e40d18cc6067407a82450a5e08341b980d1034e068c9f742f385e605c43058f1c866f17041f194ff24ea4bbc0e4874307563b5c16583368d170eb43a187770dd236ac372868b0da5229e1ca839318e9226e07e952718ad222e6f993c717292226a4d923b28b10d9e1e19581073250c411c836729b5221e3c293b8910b07fc5b54881878637a2434c8bf227e553471d81812961219e132891c82df05bc0b0885f81ee03ec01442fb87b2071c1d9826501ae0b7417d8f0090ab477c424c371230120c6109902485670f1411882b290431c9401448078a96006a3fac3cd0e7e20823efc6a1099a153a28dc6a1187500f61d2803c84cf099c28d413f86b604fa284c3c70a11143e2ca850e8a6f06ec29b460b8762182a0d6c62b03591f3e2db89048f2b134439846a38eee1a8a3c7c5451af11b5e0c786d68af70f6c2bd472b8f062832152c39305490afe1e082be8e43005c3ef471787c63b4a37bc3a11cd912c62d884b08ddb0e9451d46d38eee279235ec54511991ade1d296268d6716344404279838e09e22a9c5810aa51ab61df83c307823002335c3bf07822ffa329c3bd1bd918ce2c28f0c8c3f21e41cc91508c030e5c6c2455b8d4234fa21ec395116908b621e93c6809f08b4027804b122d00e65c882a518e5005e00b835b0072296a28dcaa501e62a1a081c10320dd12261a98fc888e7094c8634347885a19ac1a3446f8d7a1fd21a3c7170cb50c3e2ca84210a25040e081920a85871d0c3c7429f8ac249c2054d281114e1ab201cc01700724ebc054426781d603b4600422ba1f643bc22e8fa0815300e4115801700720e9c9818039015208ae084860d1ffd045e24a8cc4815300e46cd80170b7e0f540fc8893015234cc99040a9802e0d5c707913506a202a41a385bf07aa224c0e48039074e40249b18267061e08ac397853908de3e147ef8117213d08ae1a88fc905263a8c8568f8504a2156a054c0390b8a1222039d4db0e9e00f61cf8ba88073005c14983a7007a09941ab82db07a600e428d8bfd01525544914918500ee01cc115853f244e0a7a054c2db04ca0e9c9f38c488073005c01e847301fe16fc0e483d305b60d5c1328293074e0d44396830f0a7207e4161803901c23b3c624829d230e0fea01ec03d0152042224dcc3929b62de2054c03d002e383c6999517007a005c3008d332b7a0f542df81c9074e)) (q (ReplayFast.packedGroup 6 0x1b741d886e9217a532c01886af0d1e1a240f986a912d21bd41d78359077e1b7447a89490e750ebe48c8bde82cf0c344a1810712ca0ebc3ec816712d922862c188a092db4c945b548a18b0235623ecc5a9077e005c07981ed227e207421e919d193d0ebe3ec83af0dba250c18686e9299600c4347868903e61aa41ac896d0d5e23d44b88581114125c60cd8d5a91eb23d426b842d0cda0d1c29f89ed090525b685e896985d204240798fee92cb0d6457d4963833634fa4afc5830b02309a37ac6f50b0a228237ad1d901e644fc7e9881d0b0210f45e586f5171d256e2668c1e92af13445414955872a37ba4a1c9431945017604e805c92a7061c30c4951878216a42a288f6929f12f4422494b8b061f424a4c14d1d61250e1ac8b2a925b04f40f64857878216a4319413d80c204f40e941658b520592237c5831de110366f98703118a1e8425841d98b82072420641a38ef6068a06ec1c901ba0ecc01b915329fe548442b846f03b20e3c79092a127010c364a1892d061a0d6c67246bf8d7e0bf225cc3a70b8255fc8db877f2afa17041f182698e86072479882690971250e4968b349283134455644c7898e412249ec00925e23c822f7cda729b602ec2f746bd95d2464459045299be63402258c585038613842a286bd096214a249bc545232124b61ac892c86d30da46924935899a15242e34933a48e2e3a497c54515c90dae2ce92e706d6077a496c30d06ae2d3a495c43b16ad15e62bc9244925334b469a84ad1a7924966f98b3a8fff15145ae47178a8a2d82300c6170f310ffe2699480861b0ffc1868ca2881b1ddc2cd8716861b103449283ff061a13145d4430d87fe24943ff935d24ea4bbc66c818101ce312c18686008fff103449284c507fe1ffc5d44927829a04840df401581f203d49e6820f002a183a492c3ff16691ffe1ff87ff19f50ffe1ac83fe915b22fc27dccd31be632aa1ffc3ff165512ce2598e2687ff103445684fb07620ffa27dc3591baa2ba45b585a509f61bbc1cb8585077e33dc75883ef20be1a140a6881f099655e43e394bd23f5248e26b85e2923b0efc31944fb872e16141df921b1d6247bc27d8b5c8f7f4b2c3df48ad881a22b485e891c923f168c8f7491d86b22db43ff945d12330d2c5c747ff872e1ffa456c35911591e464458790915b22b45b649178dde058e2748163255d23e62ca8ecc915b0f9c2e2878b10d11ffe35085a72a611f0e17490788aff450c21d4535a4ea062c9778da10b821d0c0e4859d0a02350c05bc0b70afa13bc2fe86030e161f0a206c535115a15fc20685350ffe0d6424a8e1719f515fe2bf8535115b0d64556457f881a14d42bf8ca328be2e741f388ad042e3194a4887c710e61614631878f078633141908cd2915b1614454834d18ca32bc631457f881a14d447c83e7115a15fc10b8c71175210f4a2c882502d2210c3c78cec8aff22a42bf48f9876223e41ffc77707fd23e6456945f11f1240e5c98df3171123e624a8bde915b16141cb88a59b5222d2206c535081a1ffe1ac8ca280ff0f0c2c18f150a8a01fa206c40d0e421ffc55685a3077e33e42c1839920c2486c75391ef0996134c36186850a8a33ac7688cec910f178c562407f8732168c1f7921b1d4e207445f807e90371344830407f8c2e514c3b386fd00fd10362068aad081a2a5c1df853515a20fbc2c1921b0d864c5453885a520be1adc398925f158d10363ff840d19f11ffe1ac85348f770e54591473b8dde0db229ac535166a2cac39d8b6a8ea30d345a1473b8b3642f47ba8b2106962db22bfc49519f5150e2c0840e8a6b296c2068b2a895b165437643f98b0636a44df43038b7a4a943898297060506ae0e4874307c647dc6db92ef035649d20cbc5950e7506260cb82f9065104ae1e08916824b025c0de87ba811b023467a411fa4a612b2046c189011a0b7c3ff408d99ea062417083f904e606246b3942317b2162c0e182df05c230cc09581250242047c66683cb0efe039c62f8ccd2bbe326c1eb87510d0a150c9fe88a50ee222b4046412b831230cca118bd903860b7c17082730afe135c095877f0a6915fe0c482df199a03cc0c482e12bbe15fc92983fd200515fe0c482e12bbe0a4c2bf47ffa8460b84139959b1936359c6668c5f17b20e6c12d873d03861fc4ae345358996326c6b38c33199a317c6a4839b04b61cf41e580f30b6614d434c87f1248e34643ff91db103624bc6af45359a92577c728943b114a14d46af85610ada10a425690008ff74a042f8918e8ea3096c39e839b0ea250a43fd82f1248e55a468c4189831234da432c1872a5e079a3d6c2f104623b740c3952e8aff15fc0984751873e1cf48a1875084ef106413b91e68d4f1a149fe430d822a20720c4ccf504e606246b34277891612a4a99850e8313062413b82dd01b60e4c66686a7077e2f64629858b1aae500c2ca8b690d0a475c6b483e30b8249d437894ff03160c32353c393199a0efc45a8c53103a355c45f8615278e35a213bc18904e61a9c13b8d7f13ee4e4c3c595df20a109de1f8881f22861f1c40e873d0726326c5ec81c329b645546d3950704ee0c145b488111e4a194a353c3f1103e450c71c87ad193633346ab86150d4d1eb61f8881f22861f1c40e873d0726326c6668bd9077e096c0e191551206541a0c4c7ad19c60e4c1f7881f2286) (q (ReplayFast.packedGroup 6 0x1a637483b1299614ac03480310d120d3407d8ee302c6040c082868b0501041608283c116ce23d45b041038b521714989815f1dc60bfc17986dd03e62d3c5908b6d16ba0e542c087d1112e040c2e68a5b2c1e132c0648095085a0e120b1c01d15f504162a98b4c81f70074a65852b15f62d3c1e085a916422ba45b683950b0a225c2e6816501ef207477240e587820f1c59d40c984d603dc24680c9017101e626b91e680db03ec16a40698be217cc0d440438b7a14f429c82c30302109c2438d7a803b0bfc1798069069a010c37783df00f2039400e891704e9007600e86ef07be1714977914700da15aca9482cc81cb0bfc179806900860f7c377834d00f20994147816304e901e62ca842302e646ec28c87e129f901a617f82f300f2010c37783df03920414034874329961bc42b49505057a0c4428b9579247a47ea034c2ff05e60f7c02186ef00f203f4072834d035a0d5c2d2824103f6094c39b933b0e1201a44d0927918ad01a658480690a922c32129c07904a60bfc179804301ca0f7c377834d048217141ab878b0e724f2c97c80fd1ce9094e17f82f307be010c377807901ca04141a6824101fa06b46ea835709e21d24aa58ebd04da412462b90a1214a187429b93890bca3dfc845889f04a6114c99b426d96ae15245a681710f6901a64cf80690b95092eaad88728483165420c960d2c2615ac2ba8ec8820b01e417f82f313ee04120fdc53718ad04162e28357020a06c63c59078835b165421181730fc2550c28c4105869a0bfc179804300f203946ea835701fa1bbc1ef81c90e820ec443a954b13b63b9c34489170e5a1cdc16782d510de0c9c371838f035a07cc93f8241029a041462b4171899a351a082c44125860414251849d0de63e1c5844105a58604cc2658497130604142a48ae30b0a07ea082c985169903964b6810480f3010c771824b00f2010c37782ff05e60f7c2e2834d02c621bc3e5827502e23d7c8a3828f01ca15ac2b6826d083e1a5cada41718dde0f7c0e485bf0cce058c00082750712226203cc0432bb20bb4021807902e2181a03cc0432a9621d41d887410dde0bfc17983df03920d3418981b1122e0e3c135873710de09d43e58029286e0394990807924161fdc52441b187623b9c2cb954b07be0bd416a810104ea06c4211817312f50c4e2cb81c907d10aa66f98b42843b296c590948315d107ee2d185cd10f2209c43888bf07e224920a2c44d223d01a643c882707e22c1a021c34d00861c2417f82f306ae01a40138dd51dde16845e681fb0b9621e441383f1169d01a602182cd064610fc74e82ff05e60f7c0e482a904e209948b19383002e0c5c188831320a2408c85c821d0fba1f8c35891eb0c36421c20e82750f96159c4ca807b028a268484a806920c90c8e02183571e790b362e284dd0f2a427a147c3df2a4e07d20fdc7ff16c5047688384731f4d041607e83df2a2a06940cf8105065225c2081c5cb0b4e2db2021c34d05fe0bcc02187430b820d5c4fb92ef24ea07ec08e8737059a0bb40818b10823b0f7c0e480170abd010e17f82f30b8a010c62b80271baa007477787e10ac248041ab87330e6e1e2c1d89575286e0c8c17a81450882547c33a92c3023a501c263404385fe0bcc2e2804300da092e1ab82ec80db42f416d878a80870bfc17983df0b8a0d5c39987370e5a1e2c8ba859b2aea01b40fa81f9020215b42df828f0282092c9259517014a010c023843f094e11c421b89808497262c125906f162101b62cd95750d1e1a241d8800522ea0bfc4c683472a2e02940368047087e41d4833879b20250d1e17f82f3131a04041ef898b131e46ac43082d107060d1c3f091f1286e0c8a1a3c6dd068e07ca4c7c5c5239613743ca906f2ba2425a4c5c5c51315263617f82f307be17148a385bf132a0b3c4c5d2c3131313743ca906a93032604813498595ce2d9c2c289ca930751dc5718b491e122d624c0d0f122021e6c881497f962e37cc5924925924a2d4a258c6fb09610c9e193952292f753f428c4975874216140e942cfa5760b3c1694657951237cc54742cd859a195c9044389891a0412167c2cf230e46143288388803b03f41ef81c905ba09941d68f2f01b646cc00e497385ba09941d69290927b01ec49e497184d6481a4b6c4e52a9125a62fa85f10e4503b60768a4c92cb160c2c28aea91b3160c5b542f386ae0bca2a9cb3b28fa2d4a179c1070b46250c18682f3169e0efc2a98afb15d22dac089863314b615142a487bb96ba187e4918b568aa72d3c7718afb16d625445ae43af8c3e30e2179d0bd020e250c18682f3075e2d3c1df8b9107de207489f88d888df133469243af95f60f2c5a783af1dc62d721d7c5a30b0215148f7846f0f750bce0838943061a532c1798afb069a0f2c57483af072e0fbc40e913f1dba2d0a179c1071286154c4b282f316ba0f2c3c78879104e2d3c6f48b2092cb250c2a983cb2996041c47a8ee312c923d62c0854511e9259659f947d16c1154e0838ee3061a250c2d185530a8a2be248cc187168523d685f81870501154e57b8aef15f20efc2a9486b83362f7a3d3c4d10f4d041e1ab81068fb3025c352473b8b4e133411646f58b2a1bb443546a9a3b21a361d2868c875f066c5a941678b0a16045ba4107820e0d645b14107861a250c083896502ce0ebc1ac896c875f) (ReplayFast.packedGroup 6 0x168c2a2878f10e61f1c20e9561232205cc638441d817a0f9c10b878f10f2209c4399143025e10741868e390726217445a8b952b062e7a20ec0bd07ce085c3c78879104e21cc8a1841d1c7221740978353105e2eda20ec0bd07ce085c3c78879104e05cc5c38de9077a0d4c5d14235825e0f8c2e080bd02e62b2c3c7887110e621443e3823511be0d860fc818106c108d605e8acb0f1e21e441388730f8e05cc11a9561155908d6533885d06a629a2097c235025e1074a418c90883b04bc05e8ac6846b2f2c097c0bd0b0204bc20e82352ac21f1c439878f0f3a383c2078abc846b08d42d3844d086e0d3c21f444d82e6383c554948318d510fe0b9843f089a520c636444d8b4e05cc2a29191081a31a221fc487159510de0b98217155224dc635423582e608d43e388730b0210dc707840f158110de0b982350f8e21cc3c7879c883b04bc2c080bd083a05cc9018234883f207c1f8441d91d60f0c2c081730962318c63842858786169c39f83970386160475883ef09e6207442288bf096508d6ab08aaf1bc231d2097c235025e02f4142835b0a322f121d8c79111162e6a142c35b14d508d60978285061a0e4c2c080bd0b4a24e411a4285877e0f0c5d0423594ea298c1a58a6483b336a442e412f817a24343ce8581121a169405e84730b9621e44138871117e0d4c2c08173120604bc0cec35b070504be097885d11022ee2097cbad089a153205ec12f017a0f9c27b40bd817a04bc6d08d53033a04bc05e8d2d13ee0c3493a8da1127a06049ae8cc5077e168c0e18d0b19220a2c31982850a3e39ca0cecbcb025f02f4097835b13ee0c34ab087c7103e4d746d088730f1e0ec469a412f86b602f46d08bd3017a4bbc93a8da1031606041f1935d13ee1d0c0e481730f1e21c4428852d0df63c8416592a105fa0e3c0ec83b8817b0d4c05e812f033a0d6c11a42b7812e029a11ac1c3061a08d415b8d31087e32ca15bd48707760654a46830d056e521c1bd8195291a16144e5814d2896109c0df42b78386331c64a8d0f05163ac44938e64846b0c340e182351a6232cc21b8c80846b070c15b8d551a12323411a8cc2856f356c1298c7906963292129cdf3226e21720cec0bd179504be05e8173121a094c62b80fd1e4a06040c8818b033a04bc0b985850b4a0ca409884cb0b9a21c443c88bf104e10741cb8ea9056e33ba20ecd31083e33fa15bc85d0116343a0cecba5179e2ecc2638bc8817b02f40ce835b061a55843e3881f073a107415b948707760fb2213c0970c1d107618695610f8e21cc3c7881f073a0adc2f483ec87632174653843d18f506761ad80bd033a109c5df8b9b17ae0d2c5c6419d817a05cc3c7887110e621e445f87c7104e067428e83b1111623bc21e8ba0817b0d6c20e8c57031606440c0890d1e4a03f412985a50b0205cc19485fb0262132c2e680bd10e656143e383c3077a558466e441d86b6315c0c58191121a3c9407e82530b0216941948131099610742e645199716394c5cb44f786b634b2263c2f1246112c60b98aac890f168c557840d154d11ce2a2879c889b1344533444189a2006a213d495084d0d861b0852c825f094c62b80fd05be06440c58329025d08de2a28236887f10fc47344379a561a8c67f42efa542274215bc5a503860c3421b948f292a064c1ed80e7197234fc39f83cd0d421d9c46188c5118e1e843fe8c8504b6573415b82ef1a6a34b411784b1069110de2d2830d038632e421b9487077634fc35084410ecd10de69f8cb9038610dc220c8c3190a1fd4680443f99021fd467f44378a521dca0ced48f01ce2f045ef83c3033a231c3fe8b9d0d4224ca213cbc1061a32bc5ef819d1196209c77f419da78e2e7205ec5a5017a067443885c720aa348a0cec8bf10a2067220fcdf31a6902f60b98ce918a234146948c8905e2054c1cd8213017a415220ecbc110e221e445f882707620e54a8d8bde87d337cc5da419d9a6a37cc0ce88b08763240c5c64389917e37cc140438590e20aa645f82a8870714a45e2413d916622ec89f87a503d644fc39e81c503da081409e434790e244fc6808edd1a690c9e3ed8871227e3b7414043239d8e1e5218bcc11187a37cc617431390f2209c6f483bd181d0c462c1858119250b566128545185905962d48585112e17341e08164859f0e943e3914329da074a161c2bf07dd0af62d29190853b23ec2e5428f89a2211a136d29d250a1934241410d899604342428c551515094e62b81910316009c2b68f2501fa0f7c04b82af09ee0c9a120c2ed2a4507ee8a3826b246903962e68879104e21cc3e38871117e195c0728c431be630fa0d6cd0d1be635720b9c35900390396a488b7f17022df45c283c91bd101a681e91050a46442a00ec34d00d20bfc179817305ba0eb413280db05461a140d68357003a2bec0728b4f1d4e2daa0d6c06905fe0bcc0b981a985ba09944a6417380d20d5c00e913515f62d3c52d811315d101b63a183e127060eb416e806d1cc6228a036c3ad04ca0b7406d80c912e60a8c14e806d0051058e38b8b6682bf160c2c08b5e81f72dec543947317ed01a607d835702c601a45b58583169e47a46ea8a5a820b122c33640fb80d200741ab896515f62c845748b6b169e0e8c1e09581227e44bc07d8b6d069a2d0c46881810b52386c5ae81038d6e52aa07dc3670ea1)))) (q (q (ReplayFast.packedGroup 6 0xd6c05e801b0b8a012c96887c3003602f41ef801903f207d42b5810101fe083c0cb81bf2a6a0044050401982e6006c02586e70772171496880190b0a0c942d180bd00be108c0dd8e3d0e6a0bb408e810d01c9012e05e85c504820ba483c878b003602f412082e9036e3b1c0a684192c260064186839d060e16142ca85a3009602d41b883bb205602e492184a7099651fc0e941b78b8a262205cc2e90d5e0c340fb856b255e58340a68419092e128c758822d23aa2a6a05ac51d0b8a4ce40fc81f50ad6490cb0695b50832125c3ca8945207643ec29090f4809702f400c824105d241e4357830d00360c1c19281730b8a0abc164848d0ad655dc05a837106fa0eec0f8902b0172012c2518517029a06dc75881fb0f2a08b41158cb0816b12343a081c9228e4d8c05a87552b690b260dc92ae803302f400c8b9d14e22f7c7298b8e83f71b9c0dc8ec68097451c1b8837d20561274903401986b6006c19280bd02e6171412086e725a20ee4025805f0f9600640ae84e9037e54d4050405f87be07240c582af04ea4dbc0fd404b82e6006c37383b90dd61b6c1ef8595017a07242e2800f002200340b58423032e4dbca86856b0ae649f41c791470d2e0b24252946f09ba012c020866d00be2e0a120c01b064a1474183824106be1f2c0ae84e9255d0d7e1ef818b130e09d4957856b228d090600d830704821f2c0ae81be8483006c18383df017a0c940c8818b055e09d41358240860f05ac2118516846b05cc5d4418993ee0c1c0c440bd817a27dc00d830702e6062693a818b07c64d74977874303920d6c0c483b905de54120c4c77723ee3cc433c8dc8825f0d4c63e411f86a62ed205ec1730036047c09780151a260624262801b017a0c3409780151aca0f342ff8e271186325c3fa81c317a5062600d8015025e02f46644015863e135c00a412f86be06240b9801b017a0c3408f812f073e13141d88235003605cc08f84371246341a21bc5490b061cea11ac01b098a05cc05e811f025e0c341cf818906be0ec40e185831be6230c8a187f522aa1d3c36186850aaa08d439d8c8a876314742c183b11186450c3a7874d0d0a1b0c2aa82e3178d0d7e00d84c502e602f408f812f061a0e7c0c4835f09f6160c46188c92286210c8aa874f0d861a142aa83618b4624d465f435f8b4614742c183b1118623248a188430e9e1d3434286c30aaa24d45cc418982e6006c08f8d1d003605cc08f812f031202f4186835f19420f1417881c30b460e7c2c1873d04b657344088873116645543a786c30d0a155449a8d4c86bf13145ef4189803602f4669411f8b2a454ca478663032615b407a818905f2047c014820f012e56ea00ad487291a0dec00a412f803604bc1af80bd061a13141b08437087e4f1c4618441038611343fa8d151c1e340a226cc991c1e321a220cbc31c1e2f5221fcd651c1e34fa21bc173036632bc8df8d6a86c3006c05e812f06be0c3426283611a3637cc4618bdd03861fd464f4361825e35aa1afc0bd19a104be00d80bd061a576437381df025e0c7c2ff8d350b4a0e4ca988d64863f139417b412f803602f4357830d098a168c097822d063e155c2c28bb917624f1c35084cd107d0c7e68e8d0705c7152439d422d845a32141718549177634a40e186a285c7096c1cd8d3f0d423cdc40c42358a92322a116c393078a168c476822d0a923532116c63317bd04be00d80bd1956006c05e84c5025e16145ce412f803602f418684c5197204bc1298c6683bf1b9c04e85550832135c386868f09cd04be657812f0a922e74afa82530176143c660412f995e0e6c48f40bd804e315c064856b0322062c0cb401b817a01ac00d411782e606cc4b5406b898a00dc29a401b825e01ac00d81171ab504be035801b025e2b2454f93c71196209c549835b087a2aea035c0370179006e09780bd02e6167401b801b291a521cade837103be18ec0358077290e0dc40ca8e0f0a7e506439782e3063e441c8638fa71ae643e200dc361017a08d409787db087e0d7c1ad87db0a8a00dc18684d10b4e160400d822d19750d7e2708545006e0c342ce843725ce0d7c568443f8a8a169c2c08173078606cc8f74437806e171435782e90f16442420ec6a115450d8605e95d5046a04bca2c91a702b2033431d82af06c21f6ca4680770a7e506442643618b4e15142708361083a51640a691a7006e16041ad82e909a2171c439884b0a061b0c789849d21f510761ad8abc86c3151401b830d0b4e16041e182cb872647ba01bd5d5006e062c2f382ae806f0f7c3e581f902b200dc2b5871c846b04bc05e859d046a383ca468195290e2434ade837103be18ec03b94190f8508d611a82ca86bf053411942cb86b634fa11ac7db0a8a1694aea8581046a0d7c165830d06c20efc0b988a723dd0d86552844119a90d7e2c0835f02e6229c1b0435f8b020d7c00d84d1156e0ef46294361a67e347a1afc173114e4cfc66e42cba2a6064c3f6423582e6229c3ed85450b4a16041af896b19a504be26280bd846a04bc1ad8c81017a04bc5639483179508d609780bd06a62b1c5e58c910b0a318c1de8d0a825f08d409792ef02e6383c1f188a90e2601d41dc925705960d4c2754235825e0f8c2e080bd046a10743ce85a30f1e21c443988510f8e55841b08436883b08d41ad8bc0846b08d405e83e7042e) (ReplayFast.packedGroup 6 0x217c2fd822d0996307c4af817300ce08ac45d8843184a169482a4067980e309c5f485a520aa084c43988791006209c033830884ab302411acc53185108b690386a5026108ae0b9874d184a1b3460241f19a8234c48c18ce883bf0d4c68041cb80122fca0c9c3c107a207b20c6c18d05f103ee1a98c0e816b2edc71c8bb2811307c42e6405f8f8a1f1c0c895928017002c02f80891782017e02f800b016a03ec0898a9502e6044c1588aa3155a064c56381130b5216142ac8ad11b96173426585e30e61064e8c1841115a103ee0048bf329062a0a05ac1cb0325017e005805f1782022664294831579017e004800b03be02d4089817315a62ab4044835300bd02d62c2800902e6255c60285a50b9a21cc43c87c7104e03ec05a8bf283bf2de40e5cb8f1b2e29c20b8c2f106de3b72081ccbb0206349a08ec19b196102fe65e81031a5101661e687de8017002c0b8811d00b202fc5e08cb900c2161469a80c90456040c69240c992c632e205fc00b02e216a408e81cb0b0a172c438913f23b232e2005c1710b52047402c81cb001632142c284f10192018469a822d1a4a13342e688730f8e24a433d897480c3152469281df124634f2005c00b039616140b885a90b96047402c816506a60d1a005c1cb02e2047402c84f10b0a16a42e588730f8e21c489f817319ca277c6428d3f0c2257e40a8814f079e4fcc6de954d29c602fc030800b097a51b429286b51025072e08e8bc082e3002460d811d80b204740e58171046a09546328257194216141428c970456040c64542858a92322c2ac8923193d095e0cd8c6484ab016408e81cb02e208d412a8285051a095c11582b119910a3615885850b5213342ac85cd1b963342142c54904ae248c158855919a1095e1588cbe84ab0ac44a18cd306a60224655423b9a9a066c65f4235973a0ac45c7422b813a135c20c847f0e8613942de9537045a10bc0ae81cd839a02e20b8c22b0396047402c82350ab208ec0b28d63124605c211dc5090476248c120c3531a3508ee2848549047508d60648255048208d4491822d1ac505c62c285a91ac605c4472424183be08d6064823504ae090213dc9491ae109ae1a98d1284af13342f54255819208d42c283c10a92095412b84d7102e09da12bcd4d0446352a12ac1df0a9209066a6808904770d4c68342358b0a16a40b981f10b9a08d4679822d099a33aa11ac54919d6248c0ef8cf88457072c1e0811d00b22e3c115823502ca2f4a11ac3950a922f1c20884d717ba160c21d915f1bd108ae5c781cb02e62ea482c80c90b52047402c8bdf046a2f4c1168bc711a6133440f85cd1006160c1158bdc846b15245e381df04462f72116c09d0832135ca9b847f085e083a115c3951ae20d4c0a68bb505e251144db41cb823a01640048173045630145f98b790cd62ffc1c981c30b0a0fbc758881f029a072c61c873d0b86486a0e5c1cb1ae230b2115c11d00b200245bc85850b2a08ac61c8923183e152461684e5120e107a115c1cb185a161413d8c3b03f735c40a689ca839715240ef8c1e82cb1394181411d80b2059408e85830b0a2f7482c85cf099a077c5e3411d8b52172c08e817303e22ea20b2c05902ca00245bc8c1f1246077c61c4165899a41642e74103879603cc266889c80b3040c02c80091a5a05cc5e08c1b19ca0b0465c410380b2040c6964157a27e22fc3c6954c8207016447480091782306c2d4817319ca55848c187c50f8e34f489f88730822173469f83cf02ad02261cb885d02ca207202cc1cb00b2040c044812b192102260e58059020607ec044913f103a0fc2044c5a9078207b4077912f00c20ac45038397021e17ac75883ef099a05440a787071046198444887eb0f561f9c0448c5b0426095c12a863d258a3afc11d4209878216a4a55881d070220920fdc3c1036f054c758410382e631c442b8173036e33b41cb85a90a8a33cc15889431e16040c67c41b782e633b442b83970b0a05cc0db8cfa83e30e5c6d64059839607c45e5823507260f040fd8059173907ee469881f228638e42088bdc83e32f2c0f8823483ef21ac5ce41f1839641642d485810b9a0f04469881d227e22fc0f6953f17bd072e0048173180a064c61292032ac106de1428ea8832700245bc4191a27e22fc41a411d878216a4165410d81761842080c17319c902f60be81cb0a19006e08082971e4100261ad801b017a00442e083e3021a104c004410da8d200dc9b14101852e25da072d46f238900260048011020205cc07283b9017a49d41f1874303920d049ad40098022040400480e502e60ee405e801107c617043a1801b0b8a49d42ca81c90322062c1a080b924fa0e3c2b9826b041e0abc21185170e4e54ccada84a500823aba080c0e5017a004400d81730b8a040479083b907c61d0c0e487fb2542043408e8d8d2b7a0d4c17e411d83265572086c38f0af24c14ada410180223c8400d8297060e0b12072c0110642006a05cc5950afa12340cb403189ca16fc0ca853b24da19540e487411132122c104952b2c1a1a44248951506e200c2008c01b002202f43ce8595039216fc0ca84e50a7649b44798747091614c205ac39b2a3502862e68e8d0996221a008c01b0a02004202fc05f1769012e2b9828c8023012c00880bd06a6017e559948318f9012e008811e803355dc18a91c48023)) (q (ReplayFast.packedGroup 6 0x72406d82dd01a64bbc93a8da107c64d7437886df01ce03d407c83130302006415b8199073a002416e815b077e3ac41f78153103a316c08a8d0a82b706641a381990b0a0d8418340d3833202f400482cb073a0b741a98caf1d620fbc0a9881d117e031c0cc80bd00120b741a98caf1d6205342e282f90f16036c00a81d705ed031e66293c71ab502f605e833d001209944a680c701b6066444d85850b4a0dd404e84d702660dac2e5835f05aa3014069815b10bd0dae004819911360daa1bac5a50332002444d858512b617341b5c87323020eb460281990012226c8c18c24867b0024132894d018e066444d85851246256c71882998b2a036c3e3914323022e9c4838299081617ba063c009113630e205ec0bd018e306c2d280091c2e0664083cbff067a256c1af81991872301448e8923020e0b521afcc392306248c612433d877e16141d785cc848b161409cc3270b99031e00481c905964bbc93a83e326ba0bfc12280f501f2062c15780c7012e04e4265833d0b4a006402e822b8456349219ec09706790d1e43983270f8e0ef4ab08ca4867b066400482cb073a1694329905b067902f605e8c1b017a0b8e2d28199072e2ffc28d9531187502f600480db0332073c2e282cb05fe017400080bd09921e2c17b8cb91a7e00240cc81cf05960bfc00080bd0b0a34941718d3485ef1694357819906a632bc85a838d0bfe152431940bd85ee523405e84ed084d02f617b9487291a16fc00a83150ac615cc276837106fa03e405e80c72bad0cf60cc85850b9a132c40b8138864f0e7482d43258d4232e218ac195037d0c4e15787b886231dac29e430797fe368466440f18b4e161472a40ef897a03c407788450e0a149435a84e283ef08c40fb4289872622d20fbc2f1062106661ad8199039b44d40044199978206640e68b7903ee2f74183828880d30e4c03443078b520e4c1838bcb01ca2f4c4a9811e860f160c36685e1023d0a260e68b79033207dc5ee8bdf0b0616a41c988970b9a132c2c184cd03222f1c459843b1c722f2a0fbc1cd16f2002470b81a903ed073617c800911362e740cc81cd24ea4d740c08bb51d6a08c45c141cd8012226c5ce85c50f1621a45ef419986b22ea2072c7430b7a139470d818f033201560e68196803305ac211830700aa039400c8288859f162c1674311878e2192141c02d05050c3e2dd833c81a7034c4b941078a3a041a185c3a906d504461bb8110809b0724026430985ba219a181c27100110bce17f82f285fb0bfc083414982921afa056c4d901590be626480088597226c18642c98996173443987c722860b22025c0bb00950b262f78906858b132c2f142c1873a16040a9824a854f03ac6c7424b8b52092c2e5400986b60022146c7c72ac23562111c153046d07a61628d2c839716a421540b987365082034cdad0b99019e35d88ba80870bb4169400b987230941428c048013072c3a1806900ce002c2ce81c7001207a42de8abd017205a4a9b84e511321e54187848b183603ac1fb80428173019c03482c1157a02e411141e980d202e403381e9051a2af20f4c0b900ce085c0e5806900160024153878f28362aea05cc871039601a400482c9017246d489f84d10b4a306c075952503d2060468085bd08ad0b26004806900ce306c0058353064d0b161428d3c8583019c05c81cb00d20024153c4110eee0ba4084801f2019088e9fa840e839702e403481cb04460a367268d3c8397072c05c80690016506c6968d8b1a7d088e0e580b900d221c489f95711a7d072e0048069183502e60348067157901a600580690446506c0e5828d103a01a405c94b303950a360b981b3295508b618891e88447002403480b9044608b40b9828d227e2074a55839318e10a3600480690172088ca45822d8a862fc2111c0b900d20024438913f29162fca05cc06900ce2a52034c22d1b2e002c0e382230e860a342de871300d2386c2728243031e02e2034c22d0782019c0348ad100ce05cc5568ac7052f1b346ec428d845a002c033806915a2085c4a88ac702d20f040118dd90d860c8a10ac30b0dfe0852111c06702e62ab45698069045a019c1118ad0850b24fc3c74257a8fa0d4c1404069845a01a46cb825680d3002c1db822d0782019c208877705d20a9c6f48711103a44fc8978181095e01a410b42578016506c0338ac700ce08b42c083c1072a37a4b14881d03222b4a116c0090016019c11689570b4a095c2c185cd06a60c4a12bc0091872506c612422d8012019c4ab85810c81040624c851280cf002ca2e8dd100ce4fd42d280d902e634b40808d3d19ca38e445d88430b96152c69282e500b90406033800b1ba2517469685a51b3e0dd46bf81592baa036442f85fb045a34942658101100e34f2115cd3d100e34b2033c00b1b3e0dd41c88d7f02b25754a2e80d91ba2019c2d483c104560c4412b80e722b508ae6cf8375072235fc0ac95d528ba03646e883c10b5208ac2c1825701ce217c0f687d3227e450c40e874d087a3314366894284570f042d4822b1142095c07381ed227e207421e8cd084af08b4265905e8457217c11684cb114258a2033c00b28ba3744004817312be019c5f58bf517e21b342f0835317d9019e004800b1ba251744af8d9f06ea0e446bf8159029a575406c8067187205cc6128c050d9a19ac90d40678012) (q (ReplayFast.packedGroup 6 0x5c40a3806128ba2ba20a1c2ff028e1dec1d5829302860d6c0d181a70355050e0a395d90526073c3bd83ab02e2018476a80330b361d7438885c90d0a1284361869903e2050c5ae42699b6e0e1c93a92ef03560d04394893105761d620b8c1470ef6366c004826e828f05c40a3862f02e2051c18682ff0971096e2e08268828f0d6c595835b05e62cd41498351028e2d8a005c0610b8a0bfcae1800a82e305c40bf82cb05aa05c4186800902e6243c5908ae904b6296c05e829316c5096e0e1825b0e7a52443e293a30efe53bc5a142d580122daa0b8c293001205cc15c82cb16d60b5412d83a316c60d440b88b3485ab002459042cb80122caa0b8cb6b0e7a0f2c0b88b428573002457d426f81da09ba15bc87110e644fc3e38edd176a524463e42b586a63362159c15316b909467c485231ed240dc1289034855f2f140a18d30854751ccab08c9484ff584cada423b87560b9c9e8423786a6296a0b8c1c502e108461ce82ff04224fdcb0a80d0844b182c197402187260082111ca9b01e629ea0edd2532726076a0fac1c91126259c15d896083e333245e98351161a2c7c12d839d042609fc3f987f905662d02068c7c92bf101e64fb866506a22bec5a1839d0b0a39c41e381871dba2d743e987d50f8e1e840ea80bb00f203445ab414796862c4407e8afa81a7034cac191ff0d322cac6cd8afb0bee2c82069c22501a60c346db91f70e222d740a186c32502166c3ab41438a8a213a069c1431b36034a0a1cbff1956250c7388cc481a719ac47d8709028647643e987d50f8e1e840a38cd918e233b40c385f70a8a034c43e4147aac205ec6854143872e19ac61295a1180903f61e587ac81e3478c9c4807703e903462a480d081a712d445840d18b46133421482b510f9031e63b8c4d0426335a03cc0790832122c15c9612817b01840cc806101a601cc05e86151afe053406340bd80e627dc05e807307c617043a180d30a3a01845a78ae904462d742ca95191d92122c3bf8f30817b01cc4fb80d30b06168c0308ae91656460c0788b5d099a187a039c0d300e635fc0a682370a3a018406880bd18ad034606980731afe053411b8d9f06e244d42d1851d00c207c40fa80bd8302073c5ae80d1017901ce0a180d3073e1cf42d18061028e070c0398c57030203f41ef8b4f16da0b7c1a88b4305e20f246f987030666230c11784150fdd01ce0698143028e070c1cf858305fe01845a78b6d16561a849e388c3228601cc342823b16421a8c0eb423b874e0b841a880db05462d0c12c8818828f0184574414381a60184574828500c22db45ae83c3064e3a3430f40d595d22db41e1959d278e2caa069c0d3045617040e4851d0b36104419087771e6247dc301848b293e051c27740d380c2034ca2e8b6a81a701845b6806116d6035403080d30a8a050a069c0d301ab01845b582ff00c2166c11d8b5315da0abc2a4871701aa2d62157d0591b8d08ee2cd82ff0a3a018411d85490a8a0abc9cb8b4901ab1b9c06a42af87860184574806116ba2d5c37389491d8d0a661a58b20847701845a780611e122ba2115c06116d5050eaec8b5c81a71cfc17f85a300c21e14aec83511daa0eac9d895e302f2034c81483cd278e08ac7a190cb0602230a06ac50f08323b1c06a81430a2108ae58b8769160107c607384c1163a2ca44848b6083af0d445a14199803a2cd20add47d168504ce0ab888e823b576457c410796960a145a8410380c22d3a078c5cd077e0c9a069cadb165a2ca42068b268193018457d40c7846e2d72061c5c107b902f65b18b6d098e2ed2036c2f3061a2bca030c35b000500fe28d8bfe800700fc004806104ca0b740018199017a036c4a680c3013a135c09980e7018e01b469e8d2d23063392063cd3d1a7e16a4a71868d1a59030e004806104ca0b744a6803f000602f42d4819908de031c03680c2818f16a42c285cd10e634f4063940b03e1031e13285a90b0a1734078884910e500fe00480c701b600fa063c00900c20b7400180bd0b5206642c280c7053221cc23785cc818f0024030826505ba25340018d3c817f34b42a28d3480c3018400180bd033202fc69e85a919721aa469640bf8012385c06440618012036c01f8009017a568c2ca80030332161408180d3017e03940308871018e0d4c89f8edd1a01018600180bd0b5206642c285cb00c234d2069c5850012568c08185950b5204741a98d0128fa197c063c87110e644fc376862c818708ac67240899286460c6624003817a00240448009018e02f470b83c103320e5c2d4858503860c0c0878eb107de207440f913f0f8e44bc0f694ad006a02ac06187b30006182439e91d91335031e05e81990012031c16e80d30bd5031e08380bd078206641cb85a907de207440f88bf0f8e456c063956101e6250a08ad5a30011041e05e810701120022083c00901b602f41e081990bd63ac4083814d03ad041e05e84cd0475022616e808901a7132c1e08199072e16a42c2915b28e257d2044c5a90332161404440bd801202f416e80d3183600240cc82e31c2e169408340d38012036c05e81c905960bfc17c80d306a6045497792751b420f8c37886df01ea03e41578019014e1694237822a822b0be400482dd0b8a1abc3c58cb90ab642d201fc09d09ae1064287807909521c3436d803e81a702f400482cb05fe) (ReplayFast.packedGroup 6 0x1e60cd8069004101d60018cfa80db000c5ef406980c2019e0018b6c80c71a847874023800616142c08bce8043000c01082c7150600860b980230042018c6c58cc500ce252c6684067822a2caa031c021003500ee01d89068043008c24a8023000633ec3d385810b06356c6b580212bb234fa013c0031ab62db400485450e41008e551819b0015006e0018cd280172b4c001c1730006004c00d8003001633e42c18c451559002e208800a8037000c03c8ce48017002c03082f30006004e0308b348017000c4a1800b077e0c34009806d00121c840118a83103630e2009c0031286002c009801b06b20bca00dce170016000c4a18aad0226101c89a8baa802716a40b98009162a2554527400b800601e4005806105e63392005c003061a01e400d81710026002c60d40138b0604445a8400b80161474001894300f2004c7f68b4f19ca15241b480be80371ddc001830d00f2019a009c0791579002e001807905fa1c840048b2e8007000c00989f70015000e013801b000617b452d40278026000c2088b6a8027000c00585c103921d0c00980bd00c6009c8c18b5d16c61c4c03a8e1b11321c6c0d287be80c7002c00980bd000608ac4548b628027006c001800b07c6072400982ff00f21d0c93a92ef004e018c3a4806920b2022410b872100ea52540cf83b905dd02268c185850b4636742e68b570996178c5ae40698006296a031c00300162dac2e083e329fe4bbc93a87772b7a0d0a013c0030185006e06f800380f2000c00487210b46002c17f85c500d20e4c01380630b0a02241a980dd050a045c0d1801b0196173443987c7228657e4308874f029a02ec0a341a39a16393409cc3bd064d045e0048721050a16142d18ac715660ef408b40dd95a2076468d408980c6161417f800900f2000c01383930e42168c2e280dd0272022406585cd10e61f1c8a195f90c221d343a7814d01761b0c0a3c6852b85022604483bf064e393209cc0090e420a142c285a3158e2a8c1df8117819604e206ecad119a20efc49c40cb858a1e52031c0790006004c065835314e22ed40318e4c81970bfc00480790006009c0098bdc80d301e400180090016004c17f802700d2032c025c2a510b6000c2e280dd157a165472688730f8e450c483861100961d3a06ec003001207a439040cb80f2004c5e0406980f20bfc00480031a7a009e1f187772b060ed41038db70e16096a005c00b00c22bec03485830016009c2d480cb2306372c2e684cd01a701843dd40cb80c2030e0098ae880d3004c0058061004e0bfc1158777082201a45748b6305ae0dc44ed81790566408a034c06100262ba45b5877701a5002e01380c30b06002c390800914b647a415c400b8186009c005867715f6160c2d180688017168c2c187490726032c4ab85cd10e61f1c8a1874d0e9e1b0c34280dd2bf218440a680bb001503760098b788197160c8f485a3050a160c0658dcb0b9a1e541628ac68197004c53840c38026009c0618c3915a2044c5ee40c380f21ddc70b84110f85019e084821c804f01e401381030e420782013c079020601e460d8079004e0e7c2c1874903d22d3c55e8e4d051e21cc1e3914327be160c3e38595002601e42e28353175e241c308803b8ae6130a013c079020601e401384111a79009e03c8d3d004701e43bb81a2802700ec01180610356004c2e08615004e44d416583bf052e2d72009c02300c2019c061801316c5030e01d85830046167403081ab1c5a0ae41e08d9516b9019e01d87490046036403081ab05fe168c03380c30196088c15c83c116ae152447b40cb81b20ecc6ff830927ca23fa061c023007606ac0308afb264a2caa033c03b050a008c2ce8e2d047500ee011806116d65174011c0230b82071c03c874300ce166406182170e26139444c8e1b00ea527c01d85388187019c01180cb226a06ac0a3858303fe0e4c2e285a3022e2cac00d867720c217341de88730502450c38a80c326121d3c14d86850842037208bc5a30b0646741df8117103e41842a49143099624aa033c0230196069c0a38b5d00ce38e20d3c0230196296a0a3c02301962212011c1ab226a051c01185ed1505008e00481ab0cee008a0a3c147226a00241008b6a828f083400b81ab034e08b415c858307820a3c0a3422d95a230e46cb822c841b01e410b820d050a44d411d420d80f2085c0d3820c847700245ae420d835644d40048b65187200242d183930782057c8f740138e2616f40e3874309ca226429c848b091a090c009820d0ca247b46df422389ae09da0d5c1ab00f2040a06fc079169d037600d827f01be03740b0836481bb3794763857309ba4d4a065c3e30b820bfc3a18009019603720d5c07903562d3a10ecfff003e088a0d5c1ab03e3473400441ab80f206ac00b81e180122d3a0d5c079034e07a410b41a780f21ddc41c81a39c2e1f0a0bfc7c71ae905be0048b1923222b820a1c1e102de0bea088d3f5239a216a03cc14300c20664149814300c22d8c3bf814328460184088807915d105c60048198828704443bf93af02860d6c0bf821c828f002452d4143828e050c41c8110828f044420282b900120a4c1aa8b6b14b639341a882b682870444202821d022210140044111822205c403082f3166904460a3877b07ae04441d582ff04d2050a0b8c1470ef6366c11d41438286))))) (q (q (q (ReplayFast.packedGroup 6 0x169c08887210b36169c2e588731006007456f8ae115b20eac3c2875b15ae1b0c05c40c98192094c06e80cb1a1503761298bb48193001c06485850196371c4388873117e1f1c6f9861119fe2cfc05d80dd001103262d3801d026621c445f80c91be62b7a099c01d05390326004801d000622fc76a83828117008c2d3801d0116044406483e70786004410b95fd292a3a940b341118e42006c00e85850b9621cc3e395f92ac218848c88b1c8193022c1a8801b0191022e011808b003a038e008865d2bf9022e01185a7011604440658a57169646440718b1c8223022c1a880c881c7001c13282db2689032600e8ae08117013c04580cb1a59022e027804b803a2f02011c01d0006008c045839301c6012c00d810701921f1c40f885d168d041e00e800310b22ee2025c393003a008c2d1933f0095038e045839307ce0074011800301c61c8410b9495020e03243e388730b9616a4acc896f17ed041e001925116f50166001805881c701b406580a080db007403640df803a000c5e28ac1057a3222045c01d004626cc045801d00062f7c064c7210036007401180030546297a045c01d0046000c2d185cb10e61f1c477804f15da01660658b60809f0eac00383d300120b6ca69404b803a000c5dc80cb1a1d010e07f953c8043000c2688ad2803b010c0e68021003a012c5a183f916d5012e01081cd021e19dc02181cd16d6160c01080c90b4e2d3c00e810f0396173457d838506160d5200ec0430192073400e8021009e0f0c0cc91350096207c8a18b6b0b06581c9ca8ea71c72132c26986c30d0a2d747688b56809f07341a88b4e8087022c0e6804f0192001c010810f01be010c1db86e7205601643ed84e51c22583202cc01d0786012c154881c8087001c010810f01be032402783c3039a007402586770085012e6f4805907dd010e00383b7011640ac3448ee70dce086c98481f3047e3164010810f01be032402783c307ce169c40e88bf0ece1a6430381610086012c8d387db019a18ec0d084330a7d010e13a80428097032402581cd15f5022e0e68021021e19dc0e6804f000e008408780df019200740458b1512fa2cca045c1cd009e0324045858116b9013e0e6801d0042043c00380df009e2cd45a78b210f0a578458840df81c6318406ec695189103260e680668097207441281571ecd00ce2d180030726254c68e4021800e0324030802100662bec7778b6280670374064806111b2037c01980c900c2007459a8393041100860648061017a2bec06e80c900661674030801d01b2001c02580df02b6050c0d9822316ae152446c802081bf03240309423169d012e06e80c900661674030801d2846057c06f8e2d0366012c5ae40df803a041c59740dda8ba0322031c0610a92143c5ab40218042377a02cc3931629012e010878e8067000c064806116d90086099887080230e4c44740078022006c0038b2a8037002403087208023001c595835b004202f4019801b0b46001c18680110786012c26882451739012e0038aa28067001c0e68b2a8037001c00d40119972001e025849500420c3402c839f0b06012c00880630066169c9e38ae9118623243e3914310861844afc874d0e9e173405d814d000d016602c8063006657645b5403380c6012c010830d097e00ca06ace3916b900ce02c8021061a012c008806314b6000c03983d505fe1abc9e388c30f8e01e43a083ab0f0a00cc45583510b361d743ad90b50bfa1ca40fa85fe80f32bacab08b5e80c70d6c02cc04b092a018c02580030022008418680dd00b20352031c021061a012c00880dd00b2018c14c811716d5018e010830d0096004406e805900c6012c010830d278e230c3e3956116b9018e0088ae880b30084186839300960024030872101be0a1408880632bfa0f3435093c700b2153c461807914d904460318a6e81bf008418680610222002206ec3cd05fe037457086a1278e16142a788c300b2132c3e38b492bf218440a6867d101d03761e6806101ba57f453586a100b2153c55c84cb0bc6037a08bc0030b8a0d12088c72115a229c406595a3158d037e0308009157e568c06ec06100121c8453580cb1575004602584950022508c06440118022012c0648061278e288c5a740118022508c01081cd027e2972008c04b00420374008806128ba44d45a8834b16450046390801081bb008405e80c88023000c0088a4b0696294a064c1cd14b5030ea418b248097019c1ad804a8143000c6ad404b80420c3406180c900960efc050839f0b062292050c06100121c842d185830e920bfc00188db14ea0c9c050404b818603240018021061a2f143a4804a8187000c0648b6d00420c34001800900c21c842d180dd077e0e4c06180df116a207c41287c710863674ad18be11a9e1614ac28eb10c22132c34e40df8006568c56a40c387260efc39085a30046030a06ec0dd06b6002400195a31a810376010830d06b6018400487210006350431b82ae819705fcab040c9819207c403340c980420c340648003039a2d841428e3916ce22f4185882716a610f489a8b248193000c06481f116d90326010830d000603241c981cd16de2d842c088a528ba297a064c30d05fe000c89a801116de2d4cae4888928ba56f497240c3804e47ba03cc4cb0afd00860108079019102260018c3a80f301e401080611655) (ReplayFast.packedGroup 6 0xcc026835500be165437684fe80bf0134390918329062c72026c5490b4e01343ff404f8a92169c5ae804d96ae012e2ca8585009500ce00b8a5a804f005c071402180ce005e1ad8011001600840138009002e00cc02786350036152405f804d1a49013e00d8d3d04a60902019c01b0a9215145688ac7009a2b0a013c0330042004400d85490006009c6a6804d8b2a161400d85a30095009e01380108097106416485e28067002c0018d6a80471b0c1084021801601b41ad80210196012c2689606804300745ee400b803a001c00583ab004201840d4859b0f0a57641a8875b2bc605e4361801d15d2013c011821305664092011cb0b23362c12010c00b0f0a0eac00880212bb200cc3ff87212bc60d442cd875b0d86007403385a7009a008c027cb1723362c72026c1791496292431088308067002c3c295d90042004400e892f2b121c841138ad72bc22b62011c67729010086027800b8022001c0058021004606a4019804d00be161403981fb0b0a0f0c1c980610e7e2c845a18b5d05e221740a986f701a1017e03c8022809b018400e854504a62b7c59f86e7009900ce08180238042002c00880230786017c031821700d209ec01940698046002c010801100be038a031c05f04a62d0a02fc0090036151412995a31a15008e5a780110012005cad180be8043002c2d38011000e00842c2839d0046018403486e7009a01cc7198d71029a2bec02f81d2809b018405e8afb0b0a055c026806280e701845b1406980d200840058023078601841598eb080d3040c011404d8f8a0432011c02100160d4c01180330dce0f0c2c285a71d6256140a6832280670f0c0088033036e295c41b8b1c80671ffc390402386a62d3a010c01d06a62ba2005c06900da1614001800b00361c845a980b514bd002e008800b00da16140018545004600845a98a5f0e2e045c05a4021802215142d1800b00da0e742c280070012022402681490142165c3738515029a074c010947e804701cc00495a3000600cc698400b8006002c011801b16ce525457f40238022008c001851d06a6297c0b181170185002e008802300e6002400d85450116044c005408b8006045c698407380062d4c0898a5e80470074001835315d90046003801101de037c011873f0b4e022c0e18585073a172c438811d020e0b7c03983c905e24fcc408869904b23bec064407380c2000c57a80731dde2d02083c5a70b0a172c43987c72ac2450c0308003020e04440398f09169623e45a6411d8116161401185a70b9621cc3e3956110e20e740e1873f01be03bc0088061000e04cc16f813907920bc49f988110d32096477d811c8273576459f41338116161401185a70b9621cc3e395f9029a558443c882710e222fc077801100c204cc6f9885d169635c45a6413380c22d0a06fc023011616a40e28585073a0b0412585cb02a2053c06f8870819301840038afd06361a1406482b882233c0c57b40ef8022008c2d3808b038616141ce85cb10e221cc3e395612bf205440a780df00c2001c0018afb00e638cc5b140df917e44fc39f83cf29c65534a1f8df7040a03ba064c0db1891022e008807980c2038a011c0690023008c00880c9026601e42d3808b0b0a172c4388873117e1f1c06f8111022a04e425683548273000c6f9897f29222942088c5a70b0a172c43888bf14ba2d148c88df30e422c8a06fc5a70b0a172c43c882710e222fc00e800301be3c240b789250e41041e7848b508117008c00880c90266038a03cc02300220324099808b00da1614088811500f21bd41aa408b8046004406481330006041c2c281390e42022a09cc0031b8e2d1c09c8b52820f0074152800317c22f142c181068267006c0998dc70b0a21cc3e395f92286050c00d81331b8e21c445f813f1be6346a09fc35b0266161400d8dc710e61f1cafc8879104e450c09f81439d76455436183050422412209fc0031a82217468f413386b604cc00d85a3003a04fc2c185cb10e222fc1f4413f9786094c5db41338036168c00e800317722f842c185cb10e221e445f882710ba067208ac0070e420b6c1d384031b8d04460018b6e8197007453840c986a20044001887e8023008caec80cb0192169c011801d00b200442c285cb10f2209c06f9191022e05bc42e8b1681bf294c42e8a508197008caec83530192169c00e80cb00221af47848a528023032406f801081c7007457440df8cba012a065c1170045004600e95fd002229aa064c0232bb2008c03681150b0a000c08b808b81be022c05ac96f1649022e0018a5e80f3000c2d18a5f23222c9202cc1170011008e00e80070006008c5e6807900b2169c2e5887110e621e445f87c7104e022c1ce81110c2255846f980bb167e06b4004831b0d0a3b946248cfe811700740118bcd00b2169c2e58873228601e405a8bcb003a2f342d385cb10e222fc6f9801b019101e600e8023179a001c02c85a70b9621cc43c87c7104e022c1ce86112bf2558405d835300f2188418d8ecb0d0a3b9458e8c49101d022e00e8bcb004600745e680590116169c2e580c990e61f1c3cf8078811700745e68011003a022c1a78bbc811700743cf834f1785016601180030116016400d80cb1ab50166011808b00b21694088408b803a000c5e78be1050a006c5764023803a008c071801d11f6008c04580c90036)) (q (ReplayFast.packedGroup 6 0x6140c1863f0429019e0b493bd09ca0774a34806706e603340dd944b032e1ca44204073806e002202fc003142234da01bc0070fb600dc2db85930bb6017c036d48d032a521c48695bd06e24e2c31d80772831017e00387db006e164c92c806d0b6e0d4c89a85db0f0606cc6c8805f180a0b0c40f9143184a38e461c406d89ca01b202fc0371b220d4c15f9135039e017ca518c7110ba2ed202fc0371b220d4c15f8680806f01cc89a80070fb600dc072805f0006001c3ed8da11865017e1e0805e80eb000c2824073800e1f6c01b86d7095d00de0019135000e1f6c03980370b7e06548fc82e92b3641ca039d13500e5017e001805e80e7000c6718c33294601ca02fc05f291644fc40e8de918de327471c8c8e80e7000c6f48c9a80d716cc4ae4067abaa06fc97080cd1079013e3098219009e233422c9116809f119488840338b7a0c42003c35906b6013c0198a11000e00dc6c88ce5155a33e460287bd19f5013e1ad80331b22164c1a980671c0e28642ef856b28ae2914036806b00e6013a036c59302d20404a34406b9a7e0a0455e8d2d183634949d680eb1119019e019806728d2164c0b48733255e145c2b584990bb1019e0198007006e1e0c1a98d91009e01cc0198d9106a61e0c003803700d6013e02782bf00da0a040bd8234809f001c6828d411a622b04033804f1c7101ce129828080d701ac69e406f8b760e2a036cd1f02f630f2035c863071222ca034c70f0d81019e01b8c1c8067000c67a835b0065018e001817680670d4c0048003000e00dc0198c3280c3000c64d405fa96622ca027c8b3227e244a019c0030ee9001e0199463000e013c651405992223362027c03328c6001c0279135155a394c638404f80663644a31800719f5012e0018d668067000c003928a8043000c67a401180063c42003c00700424f3c198804b0022364401981691966331c1298ca48023012c0108007279e00446c88e39115a22ca025c021000e4f3c28e804b009e016401981691ab6094c6854059809e57bc008404f800e0084198804f006605a4696404f8042001c00883310b761384019814d0466151c0aa8d248067164c2dd88c10bf20fca010c00300420d6c65b80331952013c1298cce809f01ac00340338006001c008874906b60084550935d0a09008600180110e92001c01083e700661414566403380060efc9ae927525de060407382812bde217440e87f91012455c37d8f210d32491c6ab91cd19350046003801100664f3c19884011b2232b465d825319a900ce0018ccd002300440038033279e0cc42008d911a7a44d46b582531ca631fa025d27503160f8c97787430b2616ec0e39363201251a405b40338022001c019804b07ce44d417480032b361abc839404d8006317a025c007000607fc6b340338066000c1ad8d3b000644d47298c828067000c1ad81ff1a710046008801b000e4f3c2008d91156a094c56a4011800e006c1988401157d001e0038011002e364461d801f84a603ea00bc0031865001e019801107ce001c1cf80171b224734174906d07820fbc40e913f02ae099c77e40178006333401980070022005c8e683e705d205a446080bb073e007c6c8873d07820714836901307de207440f815704fa2a6200bc0030b5e0e7c00b4033800e0e7c008951d154600cc563806f000d00ce0018d911599009e0e2839f0e7a0bc41b781e680230d6c0108d91002234fa010c35b0011006e0018acc800f006c668800700360e4c01380210b5a37bc61c4021800e0e4c00d80211b2235aa013c01b15a100860018acf186a007e2d78dee8037006c508801d8006333200dca110006001c00d8c33000616b41c980168037000c003801b186e1c64540401b80060e4c2d780179bde2b32003c35b000d004e0018d56802344d4174876102121abc192900b003e29ec3b086af15361074a1a4007800e002469e91a728b21e0ca0f80b11c2a0edc3a0876105fe071c36c835327020f92003c35b000d002e0018d68800f000c003800910ee34fa004c0031a6d001e69c8d911a81000e0b9800b0026002c00380090022169c00b8027000631c41ff804b19d5000e00880170012006c001800709e21c84027811480370d6c001c0090b061d2400384f10016000c2e2878b003600442d38017074a009c0108c710e42013c2e5831b10e61a143e391432a0e369c8aa814d01761b0caa384190599006e004800b0606006c008807f19c900260058cf9000e576400b80070016002400e8027004231c408b8b36804320dc672401d80062ce2004c0070016016467c40078016008400b80070b0600442d3800b003a172c43987c72a0e00cc08a80090c42464458a40338016066400380170b0600442d385cb10e61f1c1d2831b2a0e450c8aa800b19da13d4a3686730d8a185c1818941136a339434395010d3e1e5a013c00b1559001e0058007004333b4005854500362cd2003c00700162cd2003c0170b0a00442d385cb10e222fc00580070012006c1328df300420b6c1a7934519b5008600880170b0a3c1c0058ce4802f002c00e8ba8802301d4005c0210016460c2c2801700c200440138595124600cc272890710e6034c03385a70cbd00ce03080330a922d8a019c06116ad009e010800b2306005c0308b5c8017005c005822a804301e400bc00b0022005c010802716d6) (q (ReplayFast.packedGroup 6 0x6c01a877d15a500d62c583a5003623c41e78789157a041c563918300420fbc67b881d103e0d3489f88bf0f8e2accaa694e3287e369ca838183030a08e41b380ab0ce200d41568262820f006c0728acb28fa08dc55940e3ab3a1d9431f858b272a33dc36580e282071df49ce40f78782536477e406580ca2fcc07b8061279e2c8207bcc7d00ca2fcc64b806101ee2e3c0588a2506c632143be8c9f01ba328207bc0f70206321207bc06100ca2fcc2dd80f70a0e327a07bcc7d192e018407b802102ea32442c6941d04a6328207bc35916410196590812f020632141e080f7171e0e5c0328c9682070d6c59040f780c2164c64b941d1942095c59040df8f061b9c6e485df092e4e92066d3a1159502c618594230fb6001c19880e8814300641ae40598376049201ec479008e109201bc45b233e20a2010c021006e33e42c880591076301201bcb3500b2301401080a1155a02c401e80cd19ca00dc6798da1121a33ec8eb8ca2806f008402c8c0501422ab40588ba901be070c01b8ced0b0e4f3c66c873d0a3a13843be8cfb0b5a1c0c6f980051186231497c8815059e1e846e990a2819b033406fc02100b21db460240b18662030a01bc059180a008401b95f681430084058805981422ea402c8ce507820e5c07b80df166a0344a548aac81ef008407b961919e503de0818aad00b23394a45810719f6016467280a1175244fc07b410782062ab401085b9021a22dc3ea87a10fae1e8c01085b909aa33ac07581070d323bb476d86fb0aba3362086c103155a0164a458ce4820f1f5c3d182a682074f6c0104059804201644678aac8007000cacd408d80060232080c00304e503fe001882c81f7000c51540ef8006357a074c00316d1032e0018d1880b3000c67a805919f61e045874059800602845d48cf5079e2cd40778cf301d2163401b85db0bbe15ac79c87d30f8e032c0a6851301f631c49d7805881f7000c67a8ecb19f2125c70c40e981d203ec65140e981de33cc59a919301d21f5c3ea87fd101a0d3c6258cd90462061c3818ec281f733b40508ba9019a16241e793af18e2531ca3940ef800633d42db80cd2c2d032e0018cf52a0e33e43c38d9b18e20e846ed40a1966a032c679800319ea001c05093da8197000c67a85930b6e176c41580ca80b30d3c02c8ca281cb0f3c2da87af11861f4c6fb81eb0df61b3a06fc00319ea33943c1877d19f233ec06f87bd1559038e33886e1112a4a5206fc00319ea034e2db940c81a3028406680d28143000c67a8789019500de01b80d11846032a01bc00309e233d44da80df180a00dc0a085af000e2ea40668ce507820e5c3c1877d19f2028467d858b0da204f434187010dfa455419b943e819b000c3c48cf4806f000c06f8c0519ea163427889b50b6e139401b8ce50f0e1e046118cf919f62ea401e858b0b6a0f3c4838e090fa61f1449681ea806f000c2728cf50b6e037c6028aad0b1a13c41f383c1006e2ea41cb87830efa33e467d858b0b6a033206fc00319ea037c3c48ce481bf038c18f80de81c7000c67a858d0c85037e001814119ea4f3c66c87830efa33e467d80dd8e06514a068c00319ea163406887931809034e00c8ce481a3000c67a8789000633d42c685b309e22ea4672801907820e5c2db8a1f09ca1df467c8cfb0b16033609e8e090f8a3b32065c0cd1ba2032a066c00319ea030c55640cb800633d43c18cf919da161c3be8cfb19ca032c2db85d319e6033445995d301b21a9a066c8bf1be60ad2065c003281a33d2064c0ff0af5030e2c9915d00bd02fe38f94ce817b16dc0aa40b78b221e0c2eb40b58e8a1d1c0f9408b87c24df203fc371265501ce0018d370033000c03982731ace000c039801917b2357c61980030a1257aa00cc00300fe01cc5ec8d5f000633d4001935d1a320bc42d5927513ee4bbc07a8313012e062c0c085c107c653fc0e4808d065201746a484290116355c00c81888117138475985472b9e200203fc00300e6023413981b080f3000c5ec4073a892008e03980231aca01e472d8c3a80f333ec0bd808a8047008c03c807f1ac602d472d8c2c816b162c1b3826a80ff01fc05a939f003f007c60240b580fe0f0c1ca8e5b237e2ffa058ce5b180901fe0368509048101b62d683c30e7e070c2c59581227e22fcaa694e31bee50fc292894e804701e403f8073192e358c6b28cf30162332403682dd0b160d4c68982f10bc2008c47e40b199e61dcc4658827051102269c491e324d239640df407f80f2136472d85df0f0601fc6508d6b1876036c1e089051d0101fe26c85df0f06396c0448c9f17e601fc9928c648113036c740868509b2163c2ec85a10bbe1e0c72d8089093622cc45f8df301f502261e18397011254c419f93ba81430e5c6028cf90b1604f4a6d408b86a63472044c509048201fe284835318fa099416e82aa80f32f4c1a98bdf01ba2ea2039c78327b501b65e98d530b1223aa033c073000e1f6c03c8d9100be2ab4033806d06a60afc6298ac680e701cc02f8ad080f3000c02f8acc80e7017c00387db0b3e287c00d405fa26a00dc642807300da00dc02f8c1a80db001c3ed85b70b3a01b42ed405f800e1f6c033807306a6364401b805f038a33941cd8d3d0e7a34fc1e7828105e203ac69689df0d9a38e445988b9227e22fc408880503de37dca1f825d04be) (ReplayFast.packedGroup 6 0x18143e384cb03a23784013814d296a3512026c025226a2b0c6458d97183d012e2008008804b002426c80251a9600eea2d8008804b2d5c00480251a8e0f9c0188c1f28fa341c056834d003100c672d8008804b0024012925b006100de6a38d450f5e352a019c58b120d00c65e38d4523060332013c5632c2100767cc85231ed5005e92c8008802b044400440138bb20022008c5b70011002e7fb8ff11ff206f401b8fe6801303a400480110041002600a801301de006c03480cb06b600ec00482530015004e1ad8015003601a40658009077a0074008802100be0e4c1f68079103a207c89f87c72ac2004c018948b002d007600a801b007601d200ac06901960d6401082f1011a02ac0268079003a018c8c68013002a12dc169804b002e039c1f083c705a20964013816501dd0056055806901960d6401082f1009a01e48c6801306b601cc00a8102803b01a4065835900420bc4055835b00120e6400e804b13ee005c2d9804d00f200648c1861928d6004c0c084e5006501361ac802106b6002403480cb0202457c42e404b80d2032c005804b01de0374918401d8d5e021432786fb003a1a6403480cb06b60d643898021011a0134039822500c20ecc06b80a8810b1d8403480cb003a0f1434c806301561cf407d808506b60d6439b873300120084046804d07320bc4118828921b23ae486d90d521ae207436386cb0fe218e44048261065a148c3224085803a36dc00b80850b7a03bc079806901960d6401081f7009902166db8017003a02ac3b883d7264a0022031c08500c612240774063810a01a402680631106005c00e80cb06b203f4010408580c601a407a85bd017e1c4c04240f580d2032c03189f7002e0f1c11780ef01ba0d6c1ac802101ea0bc4196880b2286040206ec069019606040c38c57002d018e005806301de01a406580ab06b6037400440638912012e1ad800b001202ac1cc890d002e01a406583c907da20741ac808d07e900ee00880630eee012c0878069019600241de802100be0bc442e8079231a0cfc40f858b00261a14afa8595007504060558e391ba2004a07ac009003203a2034c35301d101660498058805f00bc07a806902023eda098c58d25fe4e72097d26f0bb500de27c8036816f16dc05b412d96da2cac0cd8afa820303d42258fc081f3411c86e95e71f2503d6017806908c211247dc406988ca118c0a2402f8d56446c23384512239000e16e82e100d204040178003025d00be09681c900d2023416e92ef07c603d407c802f009a49d436f94e5040504be357878b216904b603482dd05c2040a095c34d004104961928d3e8223158c99a4099a80e3a02034c0db00d20a44740406989b2036c0868e5b09b24bf426c858f27e2026458882e105ba026426c812500d21abc77081110b1e49642ef85d90ad604ac195820282570d74396865b03e61ccc9564069a81a026416e86af1dc2049408884d901b64fac170856b0b6e4ff434286950436177c588812d02620d34399806908aa07cc32d89450a1e04bc356813316be2bac57e812b166d04ce1cc94030b16161c572412f96a22cbc3668b4a825b086c357832b0cb607cc3998068824b0b7426c858f01b6176446e856f0ae20a1c14a8125066a3d2a092c4d901b6237414a82870b1e17642b8856f05ba04c419a94408223036c3498e80820f0dc4a61402f805e0a0a04cc1071cb6026408393eb024a044416e82e106b2136c2ef878300420a9439b87330906121412393f7026619ac09683eb025e0a3440f41339a7a34b462786cd08a9026616e8111024a041c72d8098825f0084629867518b504b65ee8b9d2bde2f2a04cc4d901b6237408681310132501a092c12502d605740b6808d037204bc0b482dd05c204b400c8cb91a6a306c2c6941d06a634fc4888d00825f183c935412d824a06e40b6808d284e16dc2728920824b04942c68106824b041ca06856b0a2a1364920411d8042306c08bcd3f1a02238469a4111825a041c10582e1022104562b286688223177c04e83590e5a1cdc0dd8113003249a4088411390f64962088c31d1a4904362c795552819041e1ac808c8207005c0558009264a0072066c359004102ce21a93cb0ca211d2055c101009500d61e18900803702ac568801b0f06006c0558ad10b2200d47038a828157033455e873d006a2a0c00d8107103e450c05580211c722b1c0868a7102062b2ca4a885301662acc55182e9152a39841454103819a2af400d8035150616ec083881f228602ac0108e39158e0434538810315a616341298ab307b60c3c54a8a8d03b60bb4aed410d8036041c40f91430156008471c8ac70b1a1f1c40e88bf006a2a0c2dd8ecd14b62b2c9e78ab3020637cc5694107819a2af41cc801b020e2b4c4a38d851565041e0669405157903361ad8a5a806b296c1ad80348107164c00380cc806b006c01a8ad10f06006c01a8ad10b22041c0418ad3046e2acc47080cc806b043453880351579043655e8a5b020e0bfc0334083820e006c2dc811115961df437286d30e26364416b8a7106fe044c0868ad123062b1c2c684e525b2527c041411182222af2089ca95157a0ac455141118036041c4a3817b1565043600d87791b3500d601a8107804202ae1ac8a5a806b00d43a4801b23062b1c0838ad30b7250ac559885d0a12207c3d78354806b)))) (q (q (ReplayFast.packedGroup 6 0x3466cd8afb16d62d3c068839901ed034608f8afa81932db4062d449001102fe7d180e921e102f607d80dd1f3900ee58880090f0602ec2cd875f0d7202f43a080bf1c3207941d5802717b600ec26a8497014a1cd433a824901c502fe0048783017a1d7c9ed82ec817b002405d87830ebe56241138b1100421d7caed8b20815704347bc409b9ef603747bc4007800e1f6a04cc0bf00110226359800880f31dac419406f82aa0022020c5b7113100f69348945026d008e01183cf0b6a036c26c80031b2604d40f64023919e2d3a005c35b001206ec0de806f001649ac08c812327d1002e037800b008200240dd835306b2008c023803d084a163c2fa85f1283a10e405e872300f100f61ac83530016010400481bb037a1f3c934803d0a4e1cb408b403d807a02aa011c009037a008c28b87330261008e037809901c60d640058041001206ec0de8089018a177c76f8c2501361ca423a80c9042e008c60b40c990f64e82062c733184a026e20b84fc811301bc04c80e306b2010428e808880df02740dd80090192085c04c81bd01361cb429384711cd600240de809901361df4037409b8bbe42b4854902308ee03fc843406f837a06ec004800b06a60d64064809d042e026c03783f1103a22fc15f87330e5a1e0c2938c0f062e11b46f9851704a901be60d85bb24ea01bc8fc8091024a41ca04cc009013211ec97e40998016010400481bb037a0d4c1ac87370e5e02642ed887b24ce149c10b8119007902662dd85b72c0201e62938217007b028460b400b801206f4097800b0e6a00f439b86b2801706ec068800b24d2002403c8099042e0314293407981a2002c0979269008e00240dd849708120264b1882170266126424785270ad616e40948139027a0244150807927ee088409d413d808e099416c837107b2041c4578969027504e61a992f882533874094413381a2002c93480090376085c2c785270e5a176a097c12f001601040dd81bd24ce1cd428b83590e5e149c10b80191a562efc7058ce0825f002c068926901c504a6176831924163102071c0e3211a428406e9080801706ec00480bd037a1f3c28e80d103c610e494f85f10a8202648b9800b023f03ac00d40e381c603d4086907a81c7422c071907e822f1ca435940d1813a034410b8041022e04a45ef947d023d04a6094809d00361f34acb4129813a034408b82171a7e51f40ef41178c4e0022068c0090376032606485b7017a24842388110819316dc2ef85db08e25302062c72d0bbd02f62db853b0ac650649d04099801213642ef940d0b6e16e4020835306b2028408b80d081070264064405989b2177ca06856b0b1e0324740875316b5010600481bb037a02fc460804100b2001c0418217017a5514a0c4059837a164c1f98373118204a4062811100b1048e0de81bb001204642dd81f907be34cc93541198b7607e41bd926b012e048c30781110295009622e8024821f117c012410d88b60092043c0870049040e23180248203151c01240fd88a6009207dc451004903d6227802481e7112c01240ef88920092074c4470049038e222802481bb110c01240d788ce0092066c4650049032e23080248193136408640b3815202ca00cc3e70031030e0648da2817f043c061403d8c4600f205dd415001102c62c58366814f003405340ab842e57641aa40a980121df4b0c409185ca000c175408d8282085ca23835480ab1394121926d031e0152042c5df001101f626a800880f3163c1509633095501d62db812e80db01d40588afb01d601b40eb938d01b2245448587da80eb4e3406c801a80e7133c012406da8862db2034c00900fa472c23486592386019e2c7925880c7163c00440618012196403e85b72385017e2bb85730a6214cc1a4404f809e1214012404d88520092017c483005e0092025c8d7004901262ca858b074a1f1c8a1890703aa536c2b987e8804b00941ad8b568087586400440378f120022012c0251a49009e4678008804b0024a248d4d004a006c0218e4f006e010c01383c317de54ec6f440438086307c0248d9700920f9c004802500962f1c06180271635012e024804d004e0f0c2c58c631915012602186fb009a009c01283c30e7e00241f38a9114fa16c404881c5153a01245e3858b2b0201b41b3913f117e085c68394e32a9a1d9c2db80e7097a060434c917d108a472c26f4049804a00240248aab28c62952024c02507ce0bfc0338a548087009400d8037804e322c2d88009009a0f0c6f4881f0f8e3b2c5e383e7004a208c3db9143103a22fc2dd87610ece00dc10b8df31a0e0f6c02494ff22f6039c0108e391a8a49342658119071a02ec021852e806f0f0c0268767001216ec3b0838d04f2214c6758c531a89009e0138d4b006e44d45e34037806e33ac02f8d070732361440f8009004a0f9c40e804b2286536c34287c71b4e02ec89f83ad1d8253a4a45821f16ae32fc0378c1e80bf04ac01bc04b04e200941e1800907ce2d5c0618bc7009a460cace803713e2351460f85b50da250fc07282170dfa038a01bcb570012012c1f3802501862f1c0269183004e4f3c683825310ba00dc40f404d804e352a025c0250035009e0138397178e00240258363183d012e0138397178e078c0264027809601345e380090b2200941e187830ebe322c5618c1f018216d4a4580eb0fa6) (ReplayFast.packedGroup 6 0x18c01e8497005a3e2401f93cb2712023405380d7003a093c1288f8c807f472c0238d890932125c2478063002201b4083805301ea3b041b9808f0be20de4020857d084a017c028803f17fa0c541ae406d85da014e1fe80bc807f0eb41ab8ec0805b00f4247805d005a034c318805327ee08a477081f30caa00fc008804104861f0201fc03f06b6008a01fd389128a011c8e5809101ea0dfc1ef806d01620d6401f406d891e142c0df8022807b0174036803d0c623bcc071403d80da011c8e580f900c63e24033803c80db011c8e581c100da03e202ec04700ee125c02e4077808e472c03f801b010e3e847c3804700c6014c9b0928700b60db403b803da7964e2401e808c80ff021402391cb0932024c069805304524a1c02d840b00fe4abc1b6856b128a4e244ac81fd0171024e02391cb1f0d02168e580470c623e1a03cc62907f5017602e809a80ef017487f404780e201e423680470006028a02ec09d1f46033487d403980fa013a014c35927ed000e1ad80030126002c00c805d026e02140578039005e0ce403b802901b20d641a9872d015602840c780e68157024c0058039009e0d649fb8019000604dc017807706a609b47c3835b189d029e7c480ab0a463f1c873824d219d025e04b91208093012405340f180c603c401d800b1bf903a607280e881973e2407b80d7015500f6081803d0196148c7b84013853e004a07dc0491f0103de7b78f6d021a3dc206ec03701b903d617684bb012103ce39b80ad8086580201ec0cb02063f1a00cc03d003249a401c8093015a00f400c9269211600e404990a101e6425a01ec09300c600f4077802e807b024c0018013002200f2078c73701a1029e7c090a101f64232012c0a721e643fc0128fa4807700ec07880d7021e41fa078d0a1004a4202024c04901ae03f4845400f800603bc031835b0c920244176873700ea02f406f82170ad6149c005808b001e06e439a92ae801f099424c864d0c8e125c9fc9361001e0034083930e800b192400240998132006a05cc60d003501e602380711e6901ce00885730aca51e433f853b00f202e2036c073003501ae0358be6802f002c036849f002d03be39b808480db01b404240af80ba02bc09b402780060bb2004c0270011016602c800880830104004403f807e0022076d1b1001103a6975800880eb01d400440e782260022059c0b30011019e033800881cb045400440e391ba002206fce0700110376522800881ab079400440d3ac660022068d3a1001103269358008818f48cc00440c5a37a0022061c5b9001103062dd8008817f1e0c00440bd8bb6002205cc5d7001102de2ea80088163174c00440ad815a4224065908c815b03bc07a9098814f029c878810f1f45029e06b810d1f39012e240804a8107020c05380bd21d9029e04180bd004a3e7a04ec0d701963e8204dcfa521fa040c87f4097a07e148c89140278c8e19bc9cc91970e5e009a049c4d90011022e0458f7f20fe03a4845408b8136009407d907a810702fc87b40598baa1d8a013ceed0116487a00cc0d30011000e01183590012163c26c9259004e000c04e80a7012200646bf80d902b2217c2fd40198012163c26c9259004e00642ee803106a60472001c0030073002426c92fc800700242c784d924b202b400c8111004e000c0588121024e26a404b80930fca024446e808312e21a143ec820f031a215402c80c70d8600e469e874b117220146428c4f01720082058c0090b1e136492c80ad003217740188027005e472c4a28091023a4f2c96f938922f902ae81b8f71049a40e2036c737009d01367c2908701d24252024cf7f01ea3dea01dcf8101563dfa011c0c9001201245b5875f00922dac058801b00762d0c0368b4f0786008c0048b21069637a4595881d103e1b5445f87c715d237cc6f08b630e562d72024c0b1003600ec5a1806d169e0f0c00480230b76246ca748b2b00922c846f4881d103e013445f914315d237cc13c8b630042214c06a40498162006c0368b4f00762d0c48d913515d20124026c5b10786207440f88bf0f8e450ca0887670dfe18fc34d804c809301b44df8b4e8077008ca4a85b100da2d3c1e18b6300762dac058801b29d25014a298b2b103a207c41187010dfa22fc3db87670d360122026d15529b63b2c300404980762dac5b1802307b6002402484cb09aa01348bd80f10186039c845811b020200943d88b5c8093450c3e3891b00124b74574804922aa536c7658b5d0d921e62058c031004700240608e2100462bec06080c900da2d3c5b583990162006c37c957081632dac00485b709b202c42a88ae8816300240728b5d230604aa011cafb0182032400485b700da2d3c5a180b716d6031400d84d90aa2008c57480b1164103160368b4f0f7a2bea05bc0c900da2d3c1e08009016e1d7c26c8b2100365654ab840c18012030426a8b6315f601b45a780c90bbe1e0c5b59405103a055c0c8909681832d8c57d806d169e002402680c9018a2d7406f8b6b28fa2d0c060908b02ae238a062cb63009a2bec27081010f522d0c84580c181921d844a2938925be4f2c8f1823d025901b60048789019200240368ae9018a2bec9ed801b007e55c459087d301821f1c6d3803b16d503163b68008807f366c2c780c527420d5406893af0d5e04240768351035e3feca848919007d)) (q (ReplayFast.packedGroup 5 0x30c0088023000e2f7c9078d3e8013000c00d80030022085ca3e802303be002c05f800880170f3c01180eb1e7244fc40e94050006004400385a103262f72004cd9b0022365c032400580de00060008009001e0122000c023000600044a2835b06a61f6c0599389086a17f400280c9003601ac5f140018012010c396806700460d4c1ac929d000602dc0008037002a004402a800d0076123c392800b037e23540be400d80060262005c07b2596000c008853300b20dfc49d80f51cc5002639b8023001600244bc800c8013000c39787370e6a01d400485270e5e1cdc011807500160d4c39a81b90112018c06f81b527f2022a001c0030045003e0058022801b02b40264009842e03541aa400580460034002800900fa003c23e80190cd9003e014800480130014001800d00123c9c014804b0c4a19bc041800f009500260028029000a003400980090016012c312810b0cde003c1694009801a0024005804a80270d6c048800b01050016005801301de004c006807d0116000c03e872f002e14fc1ad82170c4619bc3268737000a020428f8096802f01f4031873706a61cd40dc80d101be02240da93f8802700340058003005e01f400d808701f500360068013003a00940158047002e196433a401780460d6c006802b0836011c00e8025002601f403181f3005a122c01384ab002e4aea015c00d003a01f407280c4804b11ac08280c4803b00340128013003a00ac0184027804e3e1a018c02700de0184905402b81ba0032012c00d00fa03ba00ec00d003a00ac325886d004900ae06d802b00e2002ca7c402b803a00e4006401d808e004c006846b00c601f407080cf0836124c00e92bb0ce900760089541085e02d44104013802600acb0e800d003a011c034906e805b018c0f9886d2c3d00ae009800d003a011c034807d01c607048374013801a007403e80130be210b42188e25004a1a1402b802b018a15cc246804f0016011404f9385012a55ac01882f502963a8419d81ae804b01f40744013801a01f400c806303e618ac009401980c6006200ec07d00c6192c235862503e6006624585d100ae03b2006c019003a03cc00690e100750076079800d2396006400e926927964e243ed80cb1f12029c291810d01ae3ec200ec01901e6003400a801d01e2013a00ec019002a03cc0068024802b002c052400d92f2006402e801d0ca201e4006802d002a018c25592cb00f601cc96f4015808e000424991cb1b124b7c0088063002a15f2016c63126c23bcc3b7400da596003496f802d01a64a1c02d836c805b592424792cb001a4b7c02391cb1b12010421280a92309007602e80472396) (q (ReplayFast.packedGroup 2 0xc00d80030012004410b80c10186168461d8c1b072e002c60787030069002e06080091836030c61d83c3001630e42c58c6317e653a45ff85710ade15842b591650042460c6128033103e5012005c0030022008c06080091836030c61d82170176007a004c0030036030c0048d3f0782522c89f881d0006) (ReplayFast.packedGroup 0 0x2800100fa031c00180090022008c00380c116f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33510 : (runProg 6 (evenMask 217) (s33510,get4 s33510 0) p33510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7086,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5234,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6160,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,Z3771,(R (R Z7447 u16 16) u80 80),Z141⟩,⟨(R Z1119 u24 24),Z4779,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1868 u108 108),Z5457,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,(R Z4055 u12 12),(R (R Z7670 u24 24) u108 108),Z343⟩,⟨Z1315,(R (R Z4937 u12 12) u84 84),Z1315,Z1315⟩,⟨Z2158,(R (R Z5659 u56 56) u120 120),Z2158,Z2158⟩,⟨Z3016,Z6558,Z3016,Z3016⟩⟩,⟨⟨Z512,Z4327,Z512,Z512⟩,⟨(R u93 Z1492 93),(R Z5077 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z5968,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,(R (R Z6787 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7200 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z927,Z4687,Z927,Z927⟩,⟨(R u102 Z1755 102),Z5276,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3845,(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z190 u84 84)⟩,⟨Z1144,Z4821,Z1144,Z1144⟩,⟨(R u102 Z1968 102),(R (R Z5505 u56 56) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u39 Z2807 39),Z6352,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z385,(R (R (R Z4108 u12 12) u56 56) u120 120),(R (R Z7781 u64 64) u108 108),Z385⟩,⟨Z1353,(R (R (R Z4962 u12 12) u56 56) u120 120),Z1353,Z1353⟩,⟨Z2198,Z5710,Z2198,Z2198⟩,⟨Z3044,(R Z6598 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z554,Z4424,Z554,Z554⟩,⟨(R u29 Z1508 29),Z5114,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6008,Z2382,Z2382⟩,⟨Z3333,(R Z6821 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7398 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z981,(R (R Z4720 u56 56) u120 120),Z981,Z981⟩,⟨Z1819,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6258,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,Z3881,Z7498,Z261⟩,⟨Z1180,Z4858,Z1180,Z1180⟩,⟨(R u39 Z1998 39),Z5550,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2942,Z6414,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4174 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1396 92),(R Z4996 u12 12),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R Z2240 u108 108),Z5752,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6648 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,Z4475,Z618,Z618⟩,⟨(R u29 Z1556 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R Z6054 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3427,(R Z6863 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3732,(R (R Z7419 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4751,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1835,Z1835⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u102 Z292 102),Z4002,(R Z7612 u108 108),(R u102 Z292 102)⟩,⟨Z1241,(R Z4910 u12 12),Z1241,Z1241⟩,⟨(R u45 Z2084 45),Z5602,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z6464 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z492,Z4236,Z492,Z492⟩,⟨(R u29 Z1471 29),(R Z5041 u12 12),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z5856,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z6696,Z3211,Z3211⟩⟩,⟨⟨Z722,(R (R Z4538 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1594 93),Z5192,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6118,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3491,Z6963,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R Z7112 u24 24),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4658 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6170,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3794,(R (R Z7453 u16 16) u80 80),(R Z163 u12 12)⟩,⟨Z1128,(R Z4787 u84 84),Z1128,Z1128⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5463,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u102 Z2768 102),(R (R Z6330 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4071 u12 12),(R (R Z7684 u24 24) u64 64),(R Z350 u103 103)⟩,⟨(R Z1328 u28 28),(R (R Z4942 u12 12) u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2162,Z5687,Z2162,Z2162⟩,⟨(R Z3023 u60 60),(R Z6568 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4351,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),Z5090,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z5974,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3309 124),(R Z6799 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7277 u64 64) u108 108),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),Z4692,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u39 Z1770 39),Z5297,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z6212,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3854,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z194⟩,⟨Z1148,Z4827,Z1148,Z1148⟩,⟨(R u102 Z1973 102),Z5527,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6368,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z392,Z4123,Z7808,Z392⟩,⟨Z1378,(R Z4972 u12 12),Z1378,Z1378⟩,⟨Z2210,Z5716,Z2210,Z2210⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6608,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z558,Z4444,Z558,Z558⟩,⟨(R u93 Z1529 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z6020,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z6839,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R (R Z4735 u12 12) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1823,(R Z5342 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2603 113),Z6276,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3885,(R Z7546 u108 108),(R u102 Z277 102)⟩,⟨Z1186,Z4888,Z1186,Z1186⟩,⟨(R u39 Z2002 39),(R (R Z5573 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2963,(R Z6424 u108 108),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z452 65),Z4187,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5002 u12 12),Z1412,Z1412⟩,⟨Z2247,(R (R Z5779 u56 56) u120 120),Z2247,Z2247⟩,⟨Z3158,Z6656,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4499 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5172,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2457 u16 16),Z6078,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3454,(R Z6873 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4756,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5431,Z1845,Z1845⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6309 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z308,Z4023,(R Z7622 u64 64),Z308⟩,⟨(R Z1251 u120 120),(R (R (R Z4917 u12 12) u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2116 109),Z5607,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2985 124),(R Z6484 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z498,Z4247,Z498,Z498⟩,⟨(R u29 Z1475 29),(R (R (R Z5047 u12 12) u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z6765,Z3237,Z3237⟩⟩,⟨⟨(R Z746 u16 16),Z4551,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5206 u84 84),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2497 49),Z6130,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3503,(R (R Z7053 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7166 u64 64),(R u65 Z21 65)⟩,⟨Z883,Z4668,Z883,Z883⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3800,(R (R Z7457 u16 16) u80 80),(R Z167 u12 12)⟩,⟨Z1134,Z4803,Z1134,Z1134⟩,⟨(R u102 Z1956 102),(R (R Z5490 u56 56) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2778,(R (R Z6341 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z354,(R Z4082 u12 12),(R Z7741 u108 108),Z354⟩,⟨(R u92 Z1336 92),(R (R (R (R Z4948 u12 12) u56 56) u84 84) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2183 u108 108),Z5693,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3030 124),Z6578,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z543,Z4395,Z543,Z543⟩,⟨Z1500,Z5100,Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R Z5984 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R Z6806 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z38 1)⟩,⟨Z941,(R (R Z4696 u56 56) u120 120),Z941,Z941⟩,⟨Z1801,Z5302,Z1801,Z1801⟩,⟨(R u113 Z2558 113),Z6224,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),Z4842,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1978 39),Z5532,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6388,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4146,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1383 u28 28),(R Z4981 u12 12),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2229,Z5737,Z2229,Z2229⟩,⟨(R u124 Z3089 124),(R Z6630 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z562,Z4451,Z562,Z562⟩,⟨(R u93 Z1533 93),Z5128,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6028 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3359,Z6846,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z999,(R Z4739 u12 12),Z999,Z999⟩,⟨Z1827,(R Z5372 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6284,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z284,(R Z3974 u12 12),(R Z7556 u64 64),Z284⟩,⟨Z1196,(R (R Z4899 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u39 Z2039 39),(R (R Z5582 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2968 u60 60),Z6434,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z476,Z4207,Z476,Z476⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z5010 u12 12),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5838,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3183,Z6666,Z3183,Z3183⟩⟩,⟨⟨(R Z692 u16 16),Z4512,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z5178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6090,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3460,(R Z6900 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4764 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1851,(R (R Z5439 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4033 u56 56) u120 120),(R (R Z7645 u24 24) u108 108),(R u39 Z318 39)⟩,⟨(R u29 Z1255 29),(R Z4923 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨Z2989,Z6540,Z2989,Z2989⟩⟩,⟨⟨Z504,(R Z4274 u84 84),Z504,Z504⟩,⟨(R u93 Z1484 93),Z5060,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5938,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,Z6773,Z3260,Z3260⟩⟩,⟨⟨Z767,(R (R Z4573 u56 56) u120 120),Z767,Z767⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5215,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z6140,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R (R Z7072 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7194 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z906,Z4676,Z906,Z906⟩,⟨(R u102 Z1749 102),Z5263,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2529 49),(R Z6186 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z180,Z3818,(R (R Z7462 u16 16) u80 80),Z180⟩,⟨Z1139,Z4812,Z1139,Z1139⟩,⟨(R u102 Z1963 102),Z5497,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2787,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4099 u12 12),(R Z7758 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u92 Z1345 92),(R Z4955 u12 12),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2187,(R (R Z5698 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u124 Z3034 124),Z6588,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z547,(R (R Z4407 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1504 29),Z5105,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z6000,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,Z6816,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7326,(R u1 Z42 1)⟩,⟨Z960,(R (R Z4715 u56 56) u120 120),Z960,Z960⟩,⟨(R Z1814 u103 103),(R (R Z5308 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z6238,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3876,(R (R (R Z7487 u16 16) u64 64) u80 80),Z244⟩,⟨Z1175,Z4849,Z1175,Z1175⟩,⟨(R u39 Z1987 39),(R (R Z5538 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),(R Z6401 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4164,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u92 Z1391 92),(R Z4990 u12 12),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2236 u108 108),Z5745,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6638 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4455 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1552,Z5137,Z1552,Z1552⟩,⟨(R u109 Z2411 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3412,Z6850,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,(R (R Z7415 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1042,(R Z4745 u12 12),Z1042,Z1042⟩,⟨Z1831,(R Z5381 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3983,(R Z7575 u24 24),(R u102 Z288 102)⟩,⟨Z1200,(R Z4906 u12 12),Z1200,Z1200⟩,⟨(R u102 Z2071 102),(R (R Z5594 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z2973 124),(R Z6448 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z486,Z4229,Z486,Z486⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5020 u12 12),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2300 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3206,Z6680,Z3206,Z3206⟩⟩,⟨⟨(R Z718 u80 80),Z4531,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6102,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3465,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1113,Z4772,Z1113,Z1113⟩,⟨Z1860,Z5447,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4043,(R (R Z7659 u24 24) u64 64),Z331⟩,⟨(R u93 Z1292 93),(R Z4930 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R Z5648 u56 56) u120 120),Z2151,Z2151⟩,⟨Z2997,Z6548,Z2997,Z2997⟩⟩,⟨⟨Z508,Z4314,Z508,Z508⟩,⟨(R u93 Z1488 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5960,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,(R (R Z6783 u16 16) u80 80),Z3293,Z3293⟩⟩,⟨⟨(R Z773 u80 80),Z4583,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1643 92),Z5224,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2510 113),Z6148,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R (R Z7076 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R Z7094 u64 64),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6162,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z147,Z3773,(R (R Z7450 u16 16) u80 80),Z147⟩,⟨Z1122,(R (R Z4780 u56 56) u120 120),Z1122,Z1122⟩,⟨(R Z1869 u108 108),Z5459,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2731,(R (R Z6325 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z347,(R (R Z4058 u12 12) u84 84),(R (R Z7671 u24 24) u108 108),Z347⟩,⟨Z1316,(R (R Z4938 u12 12) u84 84),Z1316,Z1316⟩,⟨Z2159,Z5661,Z2159,Z2159⟩,⟨Z3018,Z6560,Z3018,Z3018⟩⟩,⟨⟨Z524,Z4331,Z524,Z524⟩,⟨(R u93 Z1493 93),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z5969 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3302 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z928,Z4688,Z928,Z928⟩,⟨(R u102 Z1756 102),Z5292,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2551 113),(R Z6206 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3847,(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z191 u84 84)⟩,⟨Z1145,(R (R Z4822 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u102 Z1969 102),(R (R Z5517 u56 56) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2809 u56 56),(R Z6356 u24 24),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z386,(R Z4115 u12 12),(R Z7796 u64 64),Z386⟩,⟨Z1358,(R Z4964 u12 12),Z1358,Z1358⟩,⟨Z2199,Z5711,Z2199,Z2199⟩,⟨Z3051,(R Z6600 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z555,Z4427,Z555,Z555⟩,⟨(R u29 Z1509 29),Z5115,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6012,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,(R (R Z6822 u24 24) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u65 Z63 65)⟩,⟨(R Z983 u84 84),Z4731,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1820,(R Z5326 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6266 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3882,(R Z7500 u64 64),(R Z270 u38 38)⟩,⟨Z1181,(R (R Z4864 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u39 Z1999 39),Z5566,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2946,Z6416,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4175 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R (R (R Z4998 u12 12) u56 56) u120 120),Z1402,Z1402⟩,⟨Z2241,Z5768,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6649 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4488,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5146,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2433 u103 103),Z6062,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3430,(R (R Z6868 u64 64) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R (R Z7421 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1065,Z4753,Z1065,Z1065⟩,⟨Z1836,Z5418,Z1836,Z1836⟩,⟨(R Z2651 u56 56),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u102 Z293 102),Z4007,(R (R Z7617 u64 64) u108 108),(R u102 Z293 102)⟩,⟨(R Z1248 u84 84),(R Z4911 u12 12),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2107,Z5603,Z2107,Z2107⟩,⟨Z2982,(R (R Z6466 u24 24) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z495,(R (R Z4238 u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1472 29),(R (R (R Z5043 u12 12) u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R Z6708 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4539 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1595 93),(R Z5197 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6120,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7114 u24 24),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4659 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5251,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6172,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z164,Z3795,(R (R (R Z7454 u16 16) u80 80) u108 108),Z164⟩,⟨Z1131,(R Z4789 u84 84),Z1131,Z1131⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5469 u56 56) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2769,(R (R Z6334 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z351 u103 103),(R Z4075 u12 12),(R (R Z7687 u24 24) u64 64),(R Z351 u103 103)⟩,⟨(R Z1329 u28 28),(R (R Z4945 u12 12) u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2171,(R (R Z5689 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z6572,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z539,(R (R Z4354 u56 56) u120 120),Z539,Z539⟩,⟨(R u93 Z1497 93),Z5091,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z5976,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3314 u120 120),Z6803,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z7294 u16 16) u80 80),Z35⟩,⟨(R Z933 u84 84),(R (R Z4693 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z5298,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6216,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R (R Z7477 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1161,Z4828,Z1161,Z1161⟩,⟨(R u102 Z1974 102),(R (R Z5528 u56 56) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2835 u120 120),(R Z6374 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z395,Z4134,(R Z7845 u64 64),Z395⟩,⟨Z1380,(R (R (R Z4975 u12 12) u56 56) u120 120),Z1380,Z1380⟩,⟨Z2211,Z5732,Z2211,Z2211⟩,⟨(R u124 Z3083 124),Z6612,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z559,Z4447,Z559,Z559⟩,⟨(R u93 Z1530 93),Z5125,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6022,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3352,Z6840,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7405 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z988,(R Z4736 u12 12),Z988,Z988⟩,⟨Z1824,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6278,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3886,(R (R Z7551 u64 64) u108 108),Z281⟩,⟨Z1190,(R (R Z4890 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨Z2964,Z6426,Z2964,Z2964⟩⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨(R u92 Z1440 92),(R Z5005 u12 12),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2253,(R (R Z5784 u56 56) u120 120),Z2253,Z2253⟩,⟨(R Z3180 u64 64),Z6658,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4500 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6080,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3455,(R Z6880 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4757,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5432,Z1847,Z1847⟩,⟨(R u124 Z2662 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u39 Z309 39),Z4026,(R Z7629 u64 64),(R u39 Z309 39)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4919 u12 12),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),(R (R Z5613 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),(R Z6488 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z500,Z4250,Z500,Z500⟩,⟨(R u29 Z1476 29),(R (R (R Z5052 u12 12) u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,Z6766,Z3242,Z3242⟩⟩,⟨⟨(R Z747 u16 16),Z4563,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5209,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2499 49),Z6132,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3512,(R (R Z7068 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u65 Z22 65)⟩,⟨Z894,Z4671,Z894,Z894⟩,⟨(R Z1733 u38 38),Z5257,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2525 49),Z6178,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z3811,(R (R Z7459 u16 16) u80 80),Z172⟩,⟨Z1135,Z4806,Z1135,Z1135⟩,⟨(R u102 Z1957 102),Z5492,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2779 102),(R (R Z6342 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z357,(R Z4083 u12 12),Z7742,Z357⟩,⟨(R u92 Z1337 92),(R (R Z4951 u12 12) u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2184 u108 108),(R (R Z5694 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3031 124),Z6580,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z544,Z4402,Z544,Z544⟩,⟨(R u29 Z1501 29),Z5101,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5990,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,Z6810,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7305 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z953,Z4703,Z953,Z953⟩,⟨Z1811,(R (R Z5303 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2574,Z6226,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7484 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),(R (R Z4845 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1980 39),Z5535,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u49 Z2895 49),Z6392,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,⟨Z1386,(R Z4984 u12 12),Z1386,Z1386⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z6632 u108 108),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z563,Z4452,Z563,Z563⟩,⟨(R u93 Z1534 93),Z5131,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6030,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3372,(R Z6847 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u65 Z71 65)⟩,⟨Z1005,(R Z4740 u12 12),Z1005,Z1005⟩,⟨Z1828,(R Z5375 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6286,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,(R Z3975 u12 12),(R Z7563 u64 64),Z285⟩,⟨Z1197,(R (R Z4900 u56 56) u120 120),Z1197,Z1197⟩,⟨Z2048,(R (R Z5583 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2969 u60 60),Z6436,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z478,Z4211,Z478,Z478⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5011 u12 12),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2297 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,Z6668,Z3195,Z3195⟩⟩,⟨⟨(R Z694 u16 16),Z4515,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,Z6092,Z2469,Z2469⟩,⟨Z3462,(R (R Z6932 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z125 65)⟩,⟨Z1101,Z4766,Z1101,Z1101⟩,⟨Z1854,Z5441,Z1854,Z1854⟩,⟨(R u49 Z2687 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4034 u56 56) u120 120),(R Z7646 u24 24),(R u39 Z320 39)⟩,⟨(R u93 Z1281 93),(R Z4924 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2140,(R (R Z5639 u56 56) u120 120),Z2140,Z2140⟩,⟨Z2990,(R Z6542 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z505,(R Z4275 u84 84),Z505,Z505⟩,⟨(R u93 Z1485 93),Z5062,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5954,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R (R Z6779 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z768,(R (R Z4574 u56 56) u120 120),Z768,Z768⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5218 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6142 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,(R (R Z7073 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z26 65)⟩,⟨Z907,(R (R Z4678 u56 56) u120 120),Z907,Z907⟩,⟨(R u102 Z1750 102),(R (R Z5264 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2530 49),(R Z6188 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3823,(R (R Z7464 u16 16) u80 80),Z182⟩,⟨Z1140,Z4815,Z1140,Z1140⟩,⟨(R u102 Z1964 102),(R (R Z5499 u56 56) u120 120),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u39 Z2801 39),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4105 u12 12) u56 56) u120 120),(R Z7769 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R u92 Z1347 92),(R Z4956 u12 12),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2188 u108 108),(R (R Z5703 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),Z6592,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z548,Z4413,Z548,Z548⟩,⟨(R u29 Z1505 29),Z5109,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6002 u108 108),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3326,(R Z6817 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7335 u24 24),(R u1 Z43 1)⟩,⟨Z962,(R (R Z4716 u56 56) u120 120),Z962,Z962⟩,⟨Z1815,(R (R Z5309 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6248 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3878,(R (R (R Z7488 u16 16) u64 64) u80 80),Z247⟩,⟨Z1177,Z4852,Z1177,Z1177⟩,⟨(R u39 Z1989 39),Z5540,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),(R Z6404 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,⟨(R u92 Z1392 92),(R Z4991 u12 12),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2237 u108 108),Z5746,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3105,(R Z6640 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u92 Z599 92),Z4463,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3413,(R Z6856 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4747 u12 12) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1832,Z1832⟩,⟨Z2626,(R (R Z6296 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z289 102),Z3984,(R Z7576 u24 24),(R u102 Z289 102)⟩,⟨Z1229,(R Z4907 u12 12),Z1229,Z1229⟩,⟨Z2074,Z5596,Z2074,Z2074⟩,⟨(R u124 Z2975 124),(R Z6456 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z488,Z4231,Z488,Z488⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5036 u12 12),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2301 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3207,Z6690,Z3207,Z3207⟩⟩,⟨⟨(R Z719 u80 80),Z4534,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z5185,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6106,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3467,(R (R Z6941 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7444 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1114,Z4773,Z1114,Z1114⟩,⟨Z1863,Z5448,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z4047,(R (R Z7660 u24 24) u108 108),Z332⟩,⟨(R u93 Z1293 93),(R (R (R Z4933 u12 12) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R (R Z5649 u56 56) u120 120),Z2152,Z2152⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨Z509,Z4319,Z509,Z509⟩,⟨(R u93 Z1489 93),Z5072,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5962,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,(R (R Z6784 u16 16) u80 80),Z3294,Z3294⟩⟩,⟨⟨(R Z774 u80 80),Z4587,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1647,Z5229,Z1647,Z1647⟩,⟨(R u113 Z2511 113),Z6154,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R (R Z7078 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R Z7095 u24 24),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4656,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5243 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6164,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z148,Z3774,(R (R Z7451 u16 16) u80 80),Z148⟩,⟨Z1124,Z4782,Z1124,Z1124⟩,⟨(R Z1870 u108 108),(R (R Z5460 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,(R (R Z6326 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z348 u103 103),(R Z4062 u12 12),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z348 u103 103)⟩,⟨Z1317,(R (R Z4940 u12 12) u84 84),Z1317,Z1317⟩,⟨Z2160,Z5662,Z2160,Z2160⟩,⟨(R Z3020 u60 60),Z6562,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z529,Z4343,Z529,Z529⟩,⟨(R u93 Z1494 93),(R Z5087 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3303 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7214 u64 64),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z4689,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,(R (R Z5294 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R Z6208 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3848,(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z192 u84 84)⟩,⟨Z1146,Z4825,Z1146,Z1146⟩,⟨(R u102 Z1971 102),Z5525,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2828,Z6362,Z2828,Z2828⟩⟩,⟨⟨Z389,(R Z4119 u12 12),(R Z7797 u108 108),Z389⟩,⟨Z1360,(R Z4965 u12 12),Z1360,Z1360⟩,⟨Z2205,(R (R Z5713 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u124 Z3079 124),(R Z6604 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z556,Z4431,Z556,Z556⟩,⟨(R u29 Z1510 29),Z5120,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6016,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3337,(R Z6823 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R (R Z7402 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z984 u84 84),(R Z4733 u12 12),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,(R Z5330 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6268 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z3883,(R Z7506 u24 24),Z275⟩,⟨Z1182,Z4867,Z1182,Z1182⟩,⟨(R u39 Z2000 39),(R (R Z5568 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2952,Z6420,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4176 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5000 u12 12),Z1403,Z1403⟩,⟨Z2243,(R (R Z5770 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6651 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4496,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5147,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R Z6074 u108 108),Z2435,Z2435⟩,⟨Z3451,Z6871,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4754,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R (R Z5427 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R (R (R Z6303 u16 16) u24 24) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z294,Z4011,Z7620,Z294⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4914 u12 12),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z5604 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2983 124),(R (R Z6468 u24 24) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z496,(R (R Z4239 u56 56) u120 120),Z496,Z496⟩,⟨(R u29 Z1473 29),(R Z5045 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z6733 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z741,(R (R Z4540 u56 56) u120 120),Z741,Z741⟩,⟨Z1604,(R Z5198 u84 84),Z1604,Z1604⟩,⟨(R u49 Z2492 49),(R Z6122 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3498,(R Z7033 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7117 u24 24) u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4660 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5253,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3797,(R (R Z7455 u16 16) u80 80),(R Z165 u12 12)⟩,⟨Z1132,(R (R (R Z4795 u56 56) u84 84) u120 120),Z1132,Z1132⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5488,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2770 102),(R (R Z6336 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4076 u12 12),(R Z7734 u108 108),(R Z352 u103 103)⟩,⟨(R Z1330 u28 28),(R (R Z4946 u12 12) u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2180,Z5691,Z2180,Z2180⟩,⟨(R u124 Z3028 124),(R Z6574 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z541,Z4363,Z541,Z541⟩,⟨(R u93 Z1498 93),Z5096,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,Z6804,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R (R Z7295 u16 16) u24 24) u80 80),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4694 u56 56) u120 120),Z934,Z934⟩,⟨Z1799,(R (R Z5299 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6218,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z200 1)⟩,⟨Z1164,(R (R Z4834 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u102 Z1975 102),Z5530,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6378,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z398,Z4142,Z398,Z398⟩,⟨(R Z1381 u28 28),(R Z4978 u12 12),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2212,(R (R Z5734 u56 56) u120 120),Z2212,Z2212⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6616,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z560,Z4448,Z560,Z560⟩,⟨(R u93 Z1531 93),Z5126,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z6024,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,(R Z6841 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7407 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z992,(R Z4737 u12 12),Z992,Z992⟩,⟨Z1825,(R Z5352 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6280,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z3958 u56 56) u120 120),Z7554,(R u102 Z282 102)⟩,⟨Z1193,(R (R Z4894 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u39 Z2035 39),(R (R Z5577 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5006 u12 12),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5785 u56 56) u120 120),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3181 u64 64),Z6660,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4507,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5176,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6086,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z4758,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨(R u124 Z2668 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 Z310 39),Z4030,(R Z7643 u24 24),(R u39 Z310 39)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4920 u12 12),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),(R (R Z6492 u24 24) u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z501,Z4251,Z501,Z501⟩,⟨(R u29 Z1477 29),(R (R (R Z5053 u12 12) u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z5874,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,Z6769,Z3258,Z3258⟩⟩,⟨⟨(R Z748 u16 16),Z4564,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5210,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2502 49),Z6134,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3521,(R (R Z7069 u16 16) u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7192 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z900,Z4672,Z900,Z900⟩,⟨(R Z1735 u38 38),Z5261,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2526 49),Z6182,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3813,(R (R (R Z7460 u16 16) u64 64) u80 80),Z174⟩,⟨Z1136,(R (R Z4809 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u102 Z1961 102),Z5493,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2780 102),(R (R Z6343 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z360,(R Z4095 u12 12),(R Z7747 u64 64),Z360⟩,⟨Z1343,(R Z4953 u12 12),Z1343,Z1343⟩,⟨(R Z2185 u108 108),Z5696,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3032 124),Z6584,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z545,Z4404,Z545,Z545⟩,⟨(R u29 Z1502 29),Z5103,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5992,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3323,(R Z6811 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7307,(R u1 Z40 1)⟩,⟨Z958,Z4706,Z958,Z958⟩,⟨(R Z1812 u103 103),Z5305,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R (R Z6234 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),Z4847,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1983 39),Z5536,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2907 49),Z6396,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4152,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u92 Z1388 92),(R (R (R Z4987 u12 12) u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2232,(R (R Z5739 u56 56) u120 120),Z2232,Z2232⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z6636 u108 108),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z564,(R (R Z4453 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1535 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),Z6032,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R (R Z7413 u16 16) u80 80),Z87⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z4741 u12 12),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1829,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2615 113),Z6288,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3978,(R (R Z7571 u24 24) u108 108),(R u102 Z286 102)⟩,⟨Z1198,Z4903,Z1198,Z1198⟩,⟨(R u102 Z2067 102),Z5586,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2970 u60 60),Z6440,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z481 u12 12),Z4215,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u92 Z1451 92),(R Z5014 u12 12),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2298 45),Z5842,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3199,(R Z6672 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z695 u16 16),Z4525,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),Z5181,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2475,Z6094,Z2475,Z2475⟩,⟨Z3463,(R (R (R Z6934 u16 16) u24 24) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z126 65)⟩,⟨Z1102,Z4767,Z1102,Z1102⟩,⟨Z1856,Z5442,Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,(R (R Z4035 u56 56) u120 120),(R Z7652 u24 24),Z328⟩,⟨(R u93 Z1286 93),(R Z4925 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,(R (R Z5643 u56 56) u120 120),Z2146,Z2146⟩,⟨Z2991,(R Z6544 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z506,(R (R (R Z4298 u56 56) u84 84) u120 120),Z506,Z506⟩,⟨(R u93 Z1486 93),Z5066,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5956,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z6780 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4575 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u92 Z1637 92),Z5220,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2508 113),(R Z6144 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,(R (R Z7074 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7196 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z908,(R (R Z4679 u56 56) u120 120),Z908,Z908⟩,⟨(R u102 Z1751 102),Z5267,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2531 49),Z6194,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z3830,(R (R Z7466 u16 16) u80 80),Z185⟩,⟨Z1142,Z4816,Z1142,Z1142⟩,⟨(R u102 Z1966 102),Z5501,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2802,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z380,(R (R (R Z4106 u12 12) u56 56) u120 120),Z7770,Z380⟩,⟨(R u92 Z1348 92),(R Z4959 u12 12),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2189,(R (R Z5704 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3037,Z6594,Z3037,Z3037⟩⟩,⟨⟨Z550,Z4415,Z550,Z550⟩,⟨(R u29 Z1506 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6004 u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3327,(R Z6819 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R (R Z7342 u24 24) u64 64),(R u1 Z44 1)⟩,⟨Z979,(R (R Z4718 u56 56) u120 120),Z979,Z979⟩,⟨(R Z1817 u103 103),Z5312,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6254,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z249,Z3879,(R Z7489 u24 24),Z249⟩,⟨Z1178,(R (R Z4855 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u39 Z1993 39),Z5541,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),Z6410,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1394 92),(R Z4992 u12 12),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2238 u108 108),(R (R Z5748 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6642 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u92 Z605 92),Z4467,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1554 29),Z5141,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6046,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3417,Z6857,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R (R Z7417 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),(R Z4749 u12 12),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1833,Z1833⟩,⟨Z2628,(R (R Z6298 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3998,Z7606,Z290⟩,⟨Z1230,(R Z4908 u12 12),Z1230,Z1230⟩,⟨(R (R Z2081 u103 103) u120 120),Z5597,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z6458 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,Z4234,Z489,Z489⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R (R Z5038 u12 12) u56 56) u120 120),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2306 45),Z5852,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,Z6692,Z3208,Z3208⟩⟩,⟨⟨(R Z720 u80 80),Z4535,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),(R (R Z6110 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3488,(R (R Z6944 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R Z7445 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z4774,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5450 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R Z4050 u12 12),(R Z7661 u24 24),Z334⟩,⟨Z1304,(R Z4935 u12 12),Z1304,Z1304⟩,⟨Z2156,Z5653,Z2156,Z2156⟩,⟨Z3011,Z6554,Z3011,Z3011⟩⟩,⟨⟨Z510,Z4322,Z510,Z510⟩,⟨(R u93 Z1490 93),(R Z5073 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z776,Z4649,Z776,Z776⟩,⟨(R u92 Z1650 92),Z5230,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2512 113),Z6156,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R (R Z7080 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R (R Z7111 u24 24) u108 108),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4657 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5245,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6166 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z160,Z3793,(R (R (R Z7452 u16 16) u64 64) u80 80),Z160⟩,⟨Z1125,Z4783,Z1125,Z1125⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6328 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4069 u12 12),(R (R Z7677 u24 24) u64 64),(R Z349 u103 103)⟩,⟨Z1327,(R (R Z4941 u12 12) u84 84),Z1327,Z1327⟩,⟨Z2161,(R (R Z5668 u56 56) u120 120),Z2161,Z2161⟩,⟨(R Z3021 u60 60),Z6564,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z531,Z4345,Z531,Z531⟩,⟨(R u93 Z1495 93),Z5089,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,(R Z6794 u24 24),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7231 u24 24) u108 108),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z4691,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6210,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3852,(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z193 u84 84)⟩,⟨Z1147,Z4826,Z1147,Z1147⟩,⟨(R u102 Z1972 102),Z5526,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2831,Z6366,Z2831,Z2831⟩⟩,⟨⟨Z391,Z4122,(R Z7807 u64 64),Z391⟩,⟨Z1376,(R Z4967 u12 12),Z1376,Z1376⟩,⟨Z2209,Z5715,Z2209,Z2209⟩,⟨(R u124 Z3080 124),Z6606,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z557,Z4443,Z557,Z557⟩,⟨(R u93 Z1528 93),Z5122,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z6018,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R (R Z6828 u24 24) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R (R Z7403 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z985 u84 84),(R Z4734 u12 12),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6270,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3884,(R (R Z7511 u24 24) u64 64),Z276⟩,⟨Z1184,(R (R Z4885 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u39 Z2001 39),Z5571,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2953,(R Z6422 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R Z5001 u12 12),Z1406,Z1406⟩,⟨Z2244,(R (R Z5775 u56 56) u120 120),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6652 u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4498 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),(R Z6076 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3452,Z6872,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4755,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5430,Z1838,Z1838⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z6304 u16 16) u24 24) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z300,Z4022,Z7621,Z300⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4915 u12 12),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),Z5606,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2984 124),(R Z6472 u24 24),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z497,(R (R Z4240 u56 56) u120 120),Z497,Z497⟩,⟨(R u29 Z1474 29),(R Z5046 u12 12),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z6736 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4547,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R Z6124 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3500,(R (R Z7038 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7147,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4667,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3799,(R (R Z7456 u16 16) u80 80),(R Z166 u12 12)⟩,⟨Z1133,(R Z4798 u84 84),Z1133,Z1133⟩,⟨(R u102 Z1951 102),Z5489,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2777 102),(R (R Z6339 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z353,(R Z4079 u12 12),Z7735,Z353⟩,⟨(R u92 Z1335 92),(R (R Z4947 u12 12) u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2182,Z5692,Z2182,Z2182⟩,⟨(R u124 Z3029 124),(R Z6576 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z542,Z4379,Z542,Z542⟩,⟨(R u93 Z1499 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5980,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3318,(R Z6805 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R (R Z7298 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z936,(R (R Z4695 u56 56) u120 120),Z936,Z936⟩,⟨Z1800,Z5301,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6222,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7481 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1167,Z4837,Z1167,Z1167⟩,⟨(R u102 Z1976 102),Z5531,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6386,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4144,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1382 u28 28),(R Z4980 u12 12),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2215,Z5736,Z2215,Z2215⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6620,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z561,Z4450,Z561,Z561⟩,⟨(R u93 Z1532 93),Z5127,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z6026 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,Z6842,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z7409 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z993,(R Z4738 u12 12),Z993,Z993⟩,⟨Z1826,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6282,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z3959 u56 56) u120 120),Z7555,(R u102 Z283 102)⟩,⟨Z1195,Z4896,Z1195,Z1195⟩,⟨(R u39 Z2037 39),Z5580,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2967 u60 60),Z6432,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z465,Z4203,Z465,Z465⟩,⟨(R u92 Z1445 92),(R (R (R Z5008 u12 12) u56 56) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5788,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3182 u64 64),Z6664,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z671,Z4511,Z671,Z671⟩,⟨(R u29 Z1569 29),Z5177,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6088,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z117 65)⟩,⟨Z1091,Z4761,Z1091,Z1091⟩,⟨Z1850,Z5438,Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6313 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4031,(R Z7644 u24 24),(R u39 Z315 39)⟩,⟨Z1254,(R Z4922 u12 12),Z1254,Z1254⟩,⟨Z2133,Z5637,Z2133,Z2133⟩,⟨(R u124 Z2988 124),Z6536,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z503,Z4252,Z503,Z503⟩,⟨(R u29 Z1483 29),(R Z5056 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R Z5906 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R Z6772 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z750,Z4567,Z750,Z750⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5212,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3524,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7193 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z901,Z4673,Z901,Z901⟩,⟨Z1736,Z5262,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6184,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z178,Z3814,(R (R (R Z7461 u16 16) u80 80) u108 108),Z178⟩,⟨Z1137,Z4811,Z1137,Z1137⟩,⟨(R u102 Z1962 102),(R (R Z5495 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2782 u120 120),(R (R Z6344 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,(R Z4098 u12 12),(R Z7748 u108 108),Z366⟩,⟨(R u92 Z1344 92),(R Z4954 u12 12),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2186 u108 108),Z5697,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),Z6586,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z546,(R (R Z4406 u56 56) u120 120),Z546,Z546⟩,⟨(R u29 Z1503 29),Z5104,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5996,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7314,(R u1 Z41 1)⟩,⟨Z959,(R (R Z4714 u56 56) u120 120),Z959,Z959⟩,⟨(R Z1813 u103 103),Z5306,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7486 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1174,Z4848,Z1174,Z1174⟩,⟨(R u39 Z1984 39),Z5537,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),(R Z6400 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4163,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1389 92),(R Z4989 u12 12),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2235,(R (R Z5743 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z6637 u108 108),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z593,(R (R Z4454 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1536 93),Z5136,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3395,(R Z6849 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R (R Z7414 u16 16) u80 80),Z88⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z4744 u12 12),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1830,(R Z5380 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z3979,(R Z7572 u24 24),Z287⟩,⟨Z1199,(R (R Z4905 u12 12) u84 84),Z1199,Z1199⟩,⟨(R u102 Z2069 102),Z5587,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2972 u60 60),Z6444,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4227,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R (R Z5017 u12 12) u56 56) u120 120),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2299 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z6676,Z3205,Z3205⟩⟩,⟨⟨Z714,Z4527,Z714,Z714⟩,⟨(R u93 Z1583 93),Z5182,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),Z6096,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3464,(R (R Z6937 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z127 65)⟩,⟨Z1105,Z4771,Z1105,Z1105⟩,⟨Z1857,Z5443,Z1857,Z1857⟩,⟨(R u49 Z2694 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z329,(R (R Z4036 u56 56) u120 120),(R (R Z7653 u24 24) u108 108),Z329⟩,⟨(R u93 Z1287 93),(R Z4926 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z5645,Z2150,Z2150⟩,⟨Z2992,Z6546,Z2992,Z2992⟩⟩,⟨⟨Z507,(R (R (R Z4299 u56 56) u84 84) u120 120),Z507,Z507⟩,⟨(R u93 Z1487 93),Z5068,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5958,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3291 124),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4576 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1641,Z5221,Z1641,Z1641⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7199 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z926,(R (R Z4680 u56 56) u120 120),Z926,Z926⟩,⟨Z1753,(R (R Z5273 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3843,(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z188 u84 84)⟩,⟨Z1143,Z4819,Z1143,Z1143⟩,⟨(R u102 Z1967 102),(R (R Z5504 u56 56) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u39 Z2804 39),Z6350,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z382,(R (R (R Z4107 u12 12) u56 56) u120 120),(R Z7776 u108 108),Z382⟩,⟨(R u92 Z1349 92),(R Z4960 u12 12),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2197,Z5707,Z2197,Z2197⟩,⟨Z3042,Z6596,Z3042,Z3042⟩⟩,⟨⟨Z551,Z4418,Z551,Z551⟩,⟨(R u29 Z1507 29),Z5113,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6006,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3331,(R Z6820 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R Z7369 u64 64),(R u1 Z45 1)⟩,⟨Z980,(R (R Z4719 u56 56) u120 120),Z980,Z980⟩,⟨Z1818,(R Z5315 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6256,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,Z3880,(R Z7494 u108 108),Z255⟩,⟨Z1179,Z4857,Z1179,Z1179⟩,⟨(R u39 Z1996 39),(R (R Z5547 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2939 113),Z6412,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1395 92),(R Z4995 u12 12),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2239 u108 108),(R (R Z5749 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6644 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4468,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z5142,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6052,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,(R Z6862 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R (R Z7418 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R Z4750 u12 12),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6300 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u102 Z291 102),Z3999,Z7607,(R u102 Z291 102)⟩,⟨Z1235,(R Z4909 u12 12),Z1235,Z1235⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨Z2978,(R Z6460 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z491,Z4235,Z491,Z491⟩,⟨(R u29 Z1468 29),(R Z5040 u12 12),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z6694,Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4537 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6114,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3489,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3769,(R (R (R Z7446 u16 16) u80 80) u108 108),Z139⟩,⟨(R Z1117 u24 24),Z4777,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u108 108),Z5452,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,(R Z4051 u12 12),(R (R Z7667 u24 24) u108 108),Z340⟩,⟨Z1307,(R Z4936 u12 12),Z1307,Z1307⟩,⟨Z2157,Z5656,Z2157,Z2157⟩,⟨Z3012,Z6556,Z3012,Z3012⟩⟩,⟨⟨Z511,Z4326,Z511,Z511⟩,⟨(R u93 Z1491 93),(R Z5076 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z5966,Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z830,Z4651,Z830,Z830⟩,⟨(R Z1656 u80 80),(R (R Z5231 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2513 113),Z6158,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33510 ok33510)
