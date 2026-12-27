import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s38697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 1107986671322398776) (lf 57349)) (node (lf 12282290311) (lf 1080971124496269356) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1044909887320358920) (lf 16443547845) (lf 16443547845))) (node (node (lf 13356032135) (lf 3178821) (lf 9076870070726705397868) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 112155823800387) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162573) (lf 9298077853035035983936) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 738668409583337486) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 9371765723749927010320) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 8781397866791225835556) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 109963377180726) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1130512371275055172) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 7969822193439333613606) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1071964470836330564) (lf 1597575)) (node (lf 127555698213028) (lf 1144021519413788718) (lf 127555698213028) (lf 127555698213028)) (node (lf 40136939708425) (lf 7084369475098456277038) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 140746615816200) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3440973) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 1080981565829988419) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 9372081006510169096264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929839) (lf 7969822180245194080270) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 9372026932528314974224) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130511269615927332) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 7305739405685070168100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121508719730829) (lf 15033172035) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 112163608428616) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474265) (lf 1130534361642156102) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544902529118) (lf 9076861025044543668262) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 8560262136579375169606) (lf 4630683653)) (node (lf 26941055082509) (lf 1144021519950659638) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 8855446057362144362542) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 747674509326467084) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743115) (lf 3490135) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 94567664025616) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 1130522262853320712) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 7305649324896429572116) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724123619464) (lf 819744752043212816) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 100067101294636) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438565960) (lf 137999850012710) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323415) (lf 8781541981979301953572) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 158333969596432) (lf 819740898585133084) (lf 158333969596432) (lf 158333969596432)) (node (lf 4362543153) (lf 16912449620) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 140754334449752) (lf 1925349) (lf 1925349)) (node (lf 141304358904033) (lf 1098987168514752560) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 140753058463824) (lf 4764803079)) (node (lf 1062944631225090188) (lf 1135012667535679552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 8265042165009354391606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712109) (lf 1098955282677628940) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 9297861653864642740240) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1130537656284774412) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 7231862349700968775702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 117659421818926) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 138004682096688) (lf 1810643) (lf 1810643)) (node (lf 7852597305) (lf 1153040262869221412) (lf 7852597305) (lf 7852597305))) (node (node (lf 11611185285) (lf 1144000075715338268) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 7084360458003596869660) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 140754334679156) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1108015258624950320) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 9003074058645175894072) (lf 155659)) (node (lf 8486322024707295297670) (lf 1144008874291871788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 3342661) (lf 1153056760509939822) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 1008918479804039244) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 8855446067257749012544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 9002749776382260445198) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 3449251) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 9298023783451228373008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1130538756333289492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16309182643) (lf 828752495148138532) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 13422362691) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 123157516910646) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1130531062973005892) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 891803991053746214) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8707836088069808390212) (lf 1335443)) (node (lf 127555698196616) (lf 98966985932852) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 9076842994153359736840) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3178833) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 1080987063388209219) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040681671) (lf 9371954913417183887446) (lf 16040681671) (lf 16040681671)) (node (lf 110621361578709332567834670) (lf 972855590743834638) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 100066027552796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270018969750) (lf 137999715794980) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 138554908639412) (lf 7305793448880598712356) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 120958896808076) (lf 16107724912) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953575607) (lf 131954818023496) (lf 12953575607) (lf 12953575607)) (node (lf 17181712604) (lf 138003205521488) (lf 17181712604) (lf 17181712604)) (node (lf 141304358953199) (lf 972878680487821360) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 1153040265150922822) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 918841539252813888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 864790090139303988) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 1044912086343614476) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 105562780467216) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 1130537656016338952) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 81369229557780) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 900827137522073616) (lf 1204243) (lf 1204243)) (node (lf 499755) (lf 11543412780) (lf 499755) (lf 499755)) (node (lf 14564376776) (lf 1130534359494672422) (lf 14564376776) (lf 14564376776)) (node (lf 1144050111280365750) (lf 972867685371740196) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 900805692213452828) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 138552827412566) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130538761970434152) (lf 1925351) (lf 1925351)) (node (lf 141304224686273) (lf 129749620490288) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617434119) (lf 3309881) (lf 1108016358136594512) (lf 2617434119)) (node (lf 26941189349415) (lf 918844286085726280) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 8265105215404137693238) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930605) (lf 9003056020057410568204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 7379472327789397770256) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312604388730732592) (lf 8560036930209727168534) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516339626117) (lf 10469269532) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 139649654702126) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 17181925424) (lf 2056403) (lf 2056403)) (node (lf 1693418338862694456) (lf 9076843009546522525732) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 15369281669) (lf 810742501865848876) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115943860034904130) (lf 8855301932278463594524) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 7969624018563054534664) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1108019656671526960) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 891820483728162884) (lf 1106053)) (node (lf 12416508041) (lf 878307492130979886) (lf 12416508041) (lf 12416508041)) (node (lf 13490512007) (lf 8855337969871575646252) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 891787498379329544) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3260743) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260774) (lf 1144026463994478659) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1008916274136907848) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 9076545759876487626766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 8855355968876922372112) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 1130504671606538262) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415221) (lf 972867685371478052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 237595) (lf 13691805772) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 109964048269376) (lf 16980091061) (lf 16980091061)) (node (lf 1135030266232406172) (lf 1130538759554515012) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 141304224653501) (lf 1044926379995037734) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1153055658179723332) (lf 872488965)) (node (lf 7181033515) (lf 864791194952532022) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 7969633027961332547596) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3375445) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795126800) (lf 1144037459110920259) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15973564614) (lf 1130485978969063432) (lf 15973564614) (lf 15973564614)) (node (lf 140203907735787) (lf 8781623034677966864398) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473609) (lf 734172510832263184) (lf 3288473609) (lf 3288473609)) (node (lf 35737953558581) (lf 10469670940) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1130534359360454692) (lf 5973401685) (lf 5973401685)) (node (lf 7986896951) (lf 8707745998485074772004) (lf 7986896951) (lf 7986896951))) (node (node (lf 1228942) (lf 17046986878) (lf 1228942) (lf 1228942)) (node (lf 12819292335) (lf 117661435084876) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 138005084799056) (lf 942181) (lf 942181)) (node (lf 1153061709118619886) (lf 140749836845104) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 1044953867785797712) (lf 13221601413)) (node (lf 95119232770189) (lf 963875879145463872) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 8855355988668131672116) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1107962482066325516) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 117657408552976) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632368042000) (lf 137998104920076) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946281) (lf 972858889278717972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 79170474893328) (lf 14161191059) (lf 14161191059)) (node (lf 516123) (lf 138550008840236) (lf 516123) (lf 516123)) (node (lf 761939) (lf 138001057775664) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 1098968476817162276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400995) (lf 85767544659996) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 139653010145376) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1108015258624950299) (lf 1990891) (lf 1990891)) (node (lf 1157564759124345024) (lf 17180524592) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9076861052532334362712) (lf 10134560903)) (node (lf 61026184060967) (lf 963880284506996808) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 7527172407557188288576) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1153051256375050252) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215997189231337482) (lf 3244399) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9002857885867424759956) (lf 9297933711458680799248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 1130531059349127182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 9076861016248450646038) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 98966046916740) (lf 11544059948) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575925) (lf 112162266251316) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130522266074546232) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1153055656032239652) (lf 1040507) (lf 1040507))) (node (node (lf 30239724199943) (lf 900814494413422636) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943859833552900) (lf 7084333445201925619756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 8559964864919107715080) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 882806687403638840) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1153030369411907652) (lf 1597573)) (node (lf 15637880997) (lf 1008901984982138926) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1044909887320621064) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 3424585) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622125) (lf 131948912214083) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 8855401035659521736776) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 1044913185855242254) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1140973577) (lf 3506557) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 8855401004873196158992) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 140754333909014) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329169461) (lf 1098968476816900132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 14362632278) (lf 1946329101) (lf 1946329101)) (node (lf 9298023808193998979228) (lf 123158187999296) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 972886377069330459) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 9002983976757023670310) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1071965570347958342) (lf 1409392645)) (node (lf 15772016811) (lf 963877534855512118) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 9298077843139431333934) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 675616915288408076) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405331) (lf 1144046255204073539) (lf 3691405331) (lf 3691405331)) (node (lf 130855441318030) (lf 1130504670667014152) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 9003056021156922195982) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429028706310520840) (lf 878296495001272336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1405158271937331252) (lf 138548935098396) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287332425) (lf 137999849750566) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 1153029267752779812) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362313745) (lf 878296495806578716) (lf 4362313745) (lf 4362313745)) (node (lf 17114325167) (lf 139651667968076) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 1130533263338471512) (lf 843843) (lf 843843)) (node (lf 1148555360443678910) (lf 1044942872669356080) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1108004263508508752) (lf 1105927)) (node (lf 130303739076749) (lf 1080969474624847936) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 7379562420672666271798) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 972854491232206860) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 3195235) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 139647641436176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901350691461164236816) (lf 137998105182220) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856716849) (lf 9076843000750429503508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 945853788350218387) (lf 1080953530431176720) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564861) (lf 105564793733166) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 138003205521456) (lf 778315) (lf 778315)) (node (lf 7986815065) (lf 8707836070477622345764) (lf 7986815065) (lf 7986815065))) (node (node (lf 10773348927599370608674) (lf 1080949679992627228) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 8264916049926136627228) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130537662861443182) (lf 1990819) (lf 1990819)) (node (lf 1157563658807279808) (lf 1108004263508508720) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 1153055659521900632) (lf 11208351879)) (node (lf 61026049810471) (lf 1135017065582231619) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 8855337980866691924032) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 738668407435853838) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 3408241) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 810727103401459728) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130493676355878932) (lf 1761367) (lf 1761367)) (node (lf 140753663525096) (lf 7305658340891777351716) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1252030384766599174) (lf 12080930868) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4094074925) (lf 131953475846196) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1130537659237564472) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1044926379994775590) (lf 2056435) (lf 2056435))) (node (node (lf 10847144907794593103878) (lf 963864884029186092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 918844288368394372) (lf 7084360466799689891884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 972878680488017976) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3522827) (lf 140749837041720) (lf 90117)) (node (lf 15503515783) (lf 1135001675037114412) (lf 15503515783) (lf 15503515783)) (node (lf 12027736550504451858498) (lf 9297969755648862617644) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1098953083654111240) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122313) (lf 3195205) (lf 9076897092324469669996) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 112163272949836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1135012667535818816) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 7969732108252646506510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3375481) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 7379562399781945344016) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 1130531059751780372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 9002758795676143108132) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 112162400469046) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 107757508788251) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 9076626837863919976486) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1204363) (lf 3244321) (lf 1098986069003206724) (lf 1204363)) (node (lf 127554490237064) (lf 864790095440904244) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933703852103) (lf 7379517380278345973806) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 8560262102494514708488) (lf 15638257863) (lf 15638257863))) (node (node (lf 80396297311661228071944203) (lf 3457357) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62125695688721) (lf 1135024762163740739) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062962225558880396) (lf 1135019264605585484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897071) (lf 8560117990604973473806) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 44533509398543) (lf 3441023) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010591510958326464662) (lf 94568469331996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 1130512369127571492) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 138554908754100) (lf 828752496758816804) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 103364630315148) (lf 15033983072) (lf 103364630315148) (lf 103364630315148)) (node (lf 4228309039) (lf 13422461000) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652184) (lf 1130537660177088582) (lf 140752589652184) (lf 140752589652184)) (node (lf 14093884496544902529086) (lf 1153051258119880742) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 8707836089169320017990) (lf 4630814725)) (node (lf 59926672416805) (lf 900825483422752832) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 9371954891426951331886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145189) (lf 882782497342357516) (lf 16175145189) (lf 16175145189))) (node (node (lf 112709673787531) (lf 3211609) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 95667175669776) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 1130531058946473992) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 738671708118220820) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731948684) (lf 864780748316999696) (lf 9731948684) (lf 9731948684)) (node (lf 105565532897460) (lf 105564659515436) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1130522264866586662) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 9002902910864219226148) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 158336117080080) (lf 864780749122306076) (lf 158336117080080) (lf 158336117080080)) (node (lf 11806208975238779568176) (lf 17046683732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885)) (node (lf 141304358904001) (lf 1107994367903711280) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 1099008059235991632) (lf 1543626759)) (node (lf 1062952877763674252) (lf 1135014321366990912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258696) (lf 8855337975369133785142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 1107962482066587660) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980976582794) (lf 3228009) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 6420241635954756255760) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 140754333827084) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992432) (lf 7305649325995941199894) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836931262867980292) (lf 1144003925214478352) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564843) (lf 123156980039726) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 138005084799024) (lf 1810635) (lf 1810635)) (node (lf 7852466233) (lf 8707908128071660404772) (lf 7852466233) (lf 7852466233))) (node (node (lf 15369347237) (lf 1144021518205829148) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 7084369465202851627036) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 140754334695542) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 140753326932016) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 9076861034940148318264) (lf 286739)) (node (lf 12416508069) (lf 1144021519279570988) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504384708614) (lf 8855301941074556616748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 7969876220142187741192) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188989884648439812) (lf 3162439) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 1080976073842098252) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 9076536752677232869390) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407855638) (lf 8265042144118633463824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1130493676490096662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 882795691481890852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 13423370312) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 131953610063926) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1130533261996294212) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719069) (lf 7969885243834116915238) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8781623064364780814404) (lf 1597587)) (node (lf 1400875) (lf 107214463991860) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 9371765740242601426990) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 9076861008551869251592) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3211601) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446929) (lf 1080987068958376032) (lf 62126769446929) (lf 62126769446929)) (node (lf 13624729743) (lf 9372026971011221946454) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 1044913185855504398) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3288473613) (lf 10939924496) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 105563585773596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 1130522264732368932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 882795692287361060) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651824268) (lf 16912769148) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575599) (lf 138551887888456) (lf 12953575599) (lf 12953575599)) (node (lf 17181712600) (lf 138004279394384) (lf 17181712600) (lf 17181712600)) (node (lf 141304358953151) (lf 1044936275599491120) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 9003056051943247773766) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 105564055699520) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 9298023803242437673012) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1062926485121531916) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3440987) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 109960827043856) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843385361) (lf 1130538755527983112) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718383) (lf 1098959680723877908) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 918823943845543952) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 117659287601196) (lf 499739) (lf 499739)) (node (lf 123159866687688) (lf 1130537658029604902) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280234678) (lf 1044925280483409956) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 319523) (lf 900827138327379996) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 139652339056726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 140754334580840) (lf 1990887) (lf 1990887)) (node (lf 141304224555201) (lf 130849266335792) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 1108019656671526992) (lf 4764917767)) (node (lf 61026184060971) (lf 918844288233209928) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167996939) (lf 8855401025763917086774) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 9076842996352382992396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 7527046280379342618640) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 1130512367651176462) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 82468741185558) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810733704834072708) (lf 10940022812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056363) (lf 100067638165556) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130511270958104632) (lf 2056395) (lf 2056395)) (node (lf 1693418338057388088) (lf 1153049058962374692) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99517413499013) (lf 819749701120606252) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 9371810766343270563868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 7969633025762309292040) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 140753863868464) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 7969885260326791331908) (lf 1138821)) (node (lf 15637880999) (lf 900815593925050414) (lf 15637880999) (lf 15637880999)) (node (lf 15503909063) (lf 9298059827641410191404) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 7969885227341442498568) (lf 7986864231) (lf 7986864231))) (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 117653516222531) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1080973869248577608) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 1153012773601722382) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 9298077826646756917264) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 1130531059885998102) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 1044925280483147812) (lf 8389566549) (lf 8389566549))) (node (node (lf 221203) (lf 1335380) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 140750642249755) (lf 6510338135) (lf 6510338135)) (node (lf 139104664527037) (lf 1098969576328790054) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 972886377069412422) (lf 1409359877)) (node (lf 11745468587) (lf 900819985864613942) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 8855301942174068244526) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 666609713886167052) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124835161333678096) (lf 1135039058432458864) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13557612686) (lf 1130493675550572552) (lf 13557612686) (lf 13557612686)) (node (lf 16175194347) (lf 9002983963562884136974) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 702640711203520528) (lf 5435957257) (lf 5435957257)) (node (lf 3825655861) (lf 117658213859356) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1130537657895387172) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 8781532974780047196196) (lf 8523800679) (lf 8523800679))) (node (node (lf 1556630) (lf 17046683715) (lf 1556630) (lf 1556630)) (node (lf 1564855) (lf 123158993305676) (lf 1564855) (lf 1564855)) (node (lf 827459) (lf 138005219033168) (lf 827459) (lf 827459)) (node (lf 9445881521099734106302) (lf 891820483057057840) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074183301) (lf 3260721) (lf 1062968266563715152) (lf 11074183301)) (node (lf 130303739125925) (lf 1008911880586788928) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 9298077846437966217268) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 140746883989516) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 123154966773776) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716465226405969936) (lf 1130504670935449612) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946225) (lf 1062930883168305172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 107212048072720) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 139649520484396) (lf 417835) (lf 417835)) (node (lf 761931) (lf 138001863180336) (lf 761931) (lf 761931)) (node (lf 7986913385) (lf 1107975676206120996) (lf 7986913385) (lf 7986913385))) (node (node (lf 1466531) (lf 107212853379100) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 138554572243056) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1108015258960576620) (lf 1925315) (lf 1925315)) (node (lf 1157564759124213952) (lf 1044953867785797680) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 1153051261475323992) (lf 11208302727)) (node (lf 61027123601455) (lf 1008916278633300040) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925323) (lf 900825484228100160) (lf 1925323) (lf 1925323)) (node (lf 110016824881924623630434348) (lf 1153056753933271052) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1215997189231337478) (lf 3285391) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002839869819446395028) (lf 7084333429808762830864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1130537656418992142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 747687701318516772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 11543273516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575917) (lf 12080283700) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130531062167699512) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 1153056755543883812) (lf 1007723) (lf 1007723))) (node (node (lf 56628540203047) (lf 900814488306475052) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 7379481350381815316524) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 738665108900970504) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7969876246530466807864) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 972885277557784644) (lf 1138823)) (node (lf 15637717129) (lf 1080959579020197934) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 8855446056262632734764) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1062924286098538504) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 3457353) (lf 13490004101) (lf 13490004101)) (node (lf 26941189365777) (lf 138546787287107) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886822541) (lf 9298167929425630068808) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1098956382188994574) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 8855446040869469945872) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1130494776941264932) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1107975676205858852) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 14362001475) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1130522267014070342) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513899808129212) (lf 9076770953051996094502) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 1098987168514834502) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1008906383028650038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1080959575597416494) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 738667307924226060) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 1144052854756982908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 1130511267736879112) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 9076861011850404134926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724190736521) (lf 783715955024183312) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719541) (lf 139648446742556) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288981) (lf 1130504672680280102) (lf 6510288981) (lf 6510288981)) (node (lf 69826975031351) (lf 891802891542118436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6509797393) (lf 783715955829489692) (lf 6509797393) (lf 6509797393)) (node (lf 2089151) (lf 14362001492) (lf 2089151) (lf 2089151)) (node (lf 876579) (lf 1130534362850115672) (lf 876579) (lf 876579)) (node (lf 141304359002353) (lf 108857020432432) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 140751984590928) (lf 1006706695)) (node (lf 130304812884109) (lf 1080969471201927232) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296258756) (lf 9298023804341949300790) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 1044912086343876620) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 3309923) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 6641530507245635469328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 9076861015148939018260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 109962840309806) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 138004279394352) (lf 778267) (lf 778267)) (node (lf 7986815033) (lf 8781623046772594769956) (lf 7986815033) (lf 7986815033))) (node (node (lf 10773348923200854310916) (lf 1080971123422527516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 9297933718055750565916) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 140751984590896) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 1153056759033544792) (lf 13355835527)) (node (lf 34637770711055) (lf 1135017070347386952) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 9298059838636526469184) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 6789140487533087719438) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 9297969740255699828752) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1130494775867523092) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 747687703466000420) (lf 1990771) (lf 1990771))) (node (node (lf 1252047976952643590) (lf 12080144436) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4094074909) (lf 138550545711156) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1130538758749208632) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 1098969576328527910) (lf 2056427) (lf 2056427))) (node (node (lf 10847144912192639614982) (lf 1008900885470511148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 7379508371979579588652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 882780298319101960) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 1044936275599687736) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 9002983986652628320312) (lf 155653)) (node (lf 100617059360903) (lf 1135001672419401772) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 7379517379178834346028) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 1107960283043069960) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188959098322862084) (lf 3227973) (lf 1153055660864077932) (lf 1188959098322862084)) (node (lf 91277957943850287122137102) (lf 963882476215304259) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 8855401031261475225664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 8560027918612425900046) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171595) (lf 3408249) (lf 1171595) (lf 1171595)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1130534358286712852) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 9076545771971115532324) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 12214501430) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 138001863278660) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 882796791798988838) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335435) (lf 3277089) (lf 140750642348100) (lf 1335435)) (node (lf 1044936279761125512) (lf 900818886352986164) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874311) (lf 7527091332868290822190) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1153040260990173192) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 1144031964036055126) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472097464460) (lf 8855446073854818779212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 9002839848374808018958) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1140957193) (lf 3473791) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 90165322481691) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 134706416615604) (lf 7969822192339821985828) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 120956816359564) (lf 16107462768) (lf 120956816359564) (lf 120956816359564)) (node (lf 8523341879) (lf 117661166649416) (lf 8523341879) (lf 8523341879)) (node (lf 15101296856) (lf 1130538759688732742) (lf 15101296856) (lf 15101296856)) (node (lf 14093884496544902398014) (lf 1153052357631524902) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 8781623065464292442182) (lf 9463472261)) (node (lf 59926672416781) (lf 918839888039215168) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754491495030974873608) (lf 7379517383576880857140) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241481) (lf 76971183046668) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049483) (lf 3277145) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 98965710602256) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 1130533257969762312) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 8560027921910960783380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731948680) (lf 878307490117713936) (lf 9731948680) (lf 9731948680)) (node (lf 516157) (lf 109962706092076) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 1130531060959739942) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 9076689887159191650340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 158336117375004) (lf 864776894858919964) (lf 158336117375004) (lf 158336117375004)) (node (lf 141300197744825) (lf 123159664394326) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163)) (node (lf 141304358772929) (lf 118753162035248) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 1108015258624950352) (lf 2617368583)) (node (lf 1062952877763625100) (lf 1144019869408149568) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296242312) (lf 9298059833138968330294) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478765) (lf 140746884251660) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980775231620) (lf 3309929) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 6641602564839673528336) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771729391762) (lf 137998239137806) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577312605488510795824) (lf 738672807629848598) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182981059645083369476) (lf 1143993478645571600) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056383) (lf 131953073193006) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 135247849455643) (lf 2056413) (lf 2056413)) (node (lf 7047159865) (lf 8781695104366632828964) (lf 7047159865) (lf 7047159865))) (node (node (lf 12148056197) (lf 783720904101576748) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 7527136358968959959068) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 630578717843881992) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1108016358136594480) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3457297) (lf 9076870042139403075640) (lf 548883)) (node (lf 11208532105) (lf 878301994572759086) (lf 11208532105) (lf 11208532105)) (node (lf 14430052551) (lf 7527172396562072010796) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 8560172030501967134728) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989885118226438) (lf 3211591) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9372081002112122585152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 1153011674090078222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 8855337954478412857360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 1130494776001740822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 891802890870849572) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 13691543628) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 138550679928886) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1130534361507938372) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719037) (lf 8560181054193896308774) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1153040265016705092) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963869282075697204) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 639588116121894924) (lf 16577781959) (lf 16577781959))) (node (node (lf 909820592747806859) (lf 3244369) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11215908654132681342992) (lf 1135030264486920288) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040681615) (lf 9298240000213807661152) (lf 16040681615) (lf 16040681615)) (node (lf 13503584177088541573166) (lf 1098956382189256718) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5435957261) (lf 9664225296) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 109961632350236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1130531060825522212) (lf 1777753) (lf 1777753)) (node (lf 8523800691) (lf 7969876235535350530084) (lf 8523800691) (lf 8523800691))) (node (node (lf 12819030159) (lf 16912449603) (lf 12819030159) (lf 12819030159)) (node (lf 1581247) (lf 139651399532616) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 138004547862608) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 1098979471933243440) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 9076843028238220197958) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 105558753960000) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906183) (lf 8265042163909842763828) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 1071933684510490636) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 112159850332176) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 140754333794312) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017710) (lf 9002839851673342902292) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 15034163400) (lf 1130538757541249062) (lf 15034163400) (lf 15034163400)) (node (lf 1112522164304265398) (lf 1062939679261327396) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351843) (lf 918820090991370268) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 131956428636256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547)) (node (lf 141303419248833) (lf 134148203872304) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 140753863868496) (lf 4765048839)) (node (lf 34637904994343) (lf 109962102210632) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679563) (lf 9371909859828724056118) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 9003074034455920082956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1215980696489771014) (lf 3244397) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 6936804533563976614036) (lf 8264916043329066860560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 137998239399950) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 8560181045397803286550) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85771907383428) (lf 10469531676) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004373065187498) (lf 105565196386356) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 137453719142602) (lf 1130512370469748792) (lf 137453719142602) (lf 137453719142602)) (node (lf 1693417238545760312) (lf 9076861023945032040484) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 8412526040113556504708) (lf 864785697394393132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8265042150715703230492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 6124994647185017716744) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 140753998102576) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 8560181070686570725444) (lf 1204357)) (node (lf 15637733513) (lf 900815587818102830) (lf 15637733513) (lf 15637733513)) (node (lf 14430036103) (lf 9371846803936382615596) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3342663) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260750) (lf 117660831105108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1135017065582329928) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 78070694674446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1080943082922999824) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1130534358420930582) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 1062939679261065252) (lf 8389566517) (lf 8389566517))) (node (node (lf 221195) (lf 688195) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 12885590080) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 140754334285892) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131228) (lf 1107976775717748774) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1044943972181082182) (lf 2483101701)) (node (lf 11611234443) (lf 900827140072210486) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 9371810776238875213870) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 666609716033650700) (lf 7584161895) (lf 7584161895))) (node (node (lf 42334217707533) (lf 3424597) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333661712) (lf 1135039055815114819) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15973564558) (lf 1130494775062216712) (lf 15973564558) (lf 15973564558)) (node (lf 132507192090799) (lf 9076770939857856561166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44533509398537) (lf 878287698908119056) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543159) (lf 123155772080156) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1130538757407031332) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 9002893903664964468772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1556622) (lf 17047249022) (lf 1556622) (lf 1556622)) (node (lf 17114325175) (lf 131955086458956) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 17181925456) (lf 827427) (lf 827427)) (node (lf 1153061709118619838) (lf 107757508788272) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 1071975465952673872) (lf 13221666949)) (node (lf 130303739125901) (lf 1008911876090257472) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 9298239976024551850036) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 882782498147827724) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 131951059927056) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755344) (lf 1130511268005314572) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856913489) (lf 9002983966861419020308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 963859940119330832) (lf 14161207443) (lf 14161207443)) (node (lf 352283) (lf 98967723868206) (lf 352283) (lf 352283)) (node (lf 761883) (lf 138001997414448) (lf 761883) (lf 761883)) (node (lf 7986913369) (lf 140748494864420) (lf 7986913369) (lf 7986913369))) (node (node (lf 1351717) (lf 963856087936163868) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130538762238869612) (lf 1925283) (lf 1925283)) (node (lf 9482770506746634698944) (lf 1071975465952673840) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 1153052360986968152) (lf 13355786375)) (node (lf 61026184060943) (lf 1080973869248479299) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 7896107289032050409536) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 6051207674188580175886) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3342703) (lf 9731956875) (lf 9731956875)) (node (lf 9002857884217955877012) (lf 8264925050528321617936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 1130538755930636302) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541484) (lf 6789149506826970382372) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 98966516703364) (lf 11678277678) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362575901) (lf 117659824472116) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 1130533261190987832) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 91264834207782) (lf 2072827) (lf 2072827))) (node (node (lf 10846928735012479320070) (lf 918828892922937388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 8264925065921484406828) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 738665111048454152) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 891813886658396216) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1044942872669454404) (lf 1204359)) (node (lf 15637880969) (lf 1080959575597277230) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1098953083654373384) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490069641) (lf 3375437) (lf 13490069641) (lf 13490069641)) (node (lf 62125695688749) (lf 139648916504660) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 9371954905720602493000) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 1107963581577953294) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 9371954874934276915216) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 137999715532836) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 140748494602276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 103914386137229) (lf 15033172003) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 138551351017536) (lf 4362592311) (lf 4362592311)) (node (lf 6510288977) (lf 1130531063107223622) (lf 6510288977) (lf 6510288977)) (node (lf 9335178535360133824700) (lf 1153040263003439142) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1107994367903793222) (lf 4630618117)) (node (lf 1417261) (lf 1135007169977540662) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8855401021365870575662) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145191) (lf 738667310071709708) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098436) (lf 3408215) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282405043) (lf 1144052852273938499) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1130512367248523272) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 1153052356020912142) (lf 17114734831) (lf 17114734831))) (node (node (lf 79724123619464) (lf 878297594512916496) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 95669054717996) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 1130511269750145062) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421719) (lf 7969885242734605287460) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6510092317) (lf 783712101566103580) (lf 6510092317) (lf 6510092317)) (node (lf 1581121) (lf 15033172052) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130537661385048152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002337) (lf 972886377069330480) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1099005860212703312) (lf 1543577607)) (node (lf 846771849111306380) (lf 1080971125838446656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 9371810780636921724982) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 1062926485121794060) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 3342691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702591025331) (lf 7379400270195359711248) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 1130533258238197772) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 6125057705276382412822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004465171) (lf 1134996725959720976) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 112161863598126) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 129749620228123) (lf 680011) (lf 680011)) (node (lf 7986683961) (lf 9002983975657512042532) (lf 7986683961) (lf 7986683961))) (node (node (lf 10773348927598900822020) (lf 1134992876326379548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 7084333436405832597532) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 140754334629998) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1099005860212703280) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 9076861061328427384936) (lf 11208417415)) (node (lf 61026049777679) (lf 1144024267454660680) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 7231862345302922264590) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 8264961079325340647440) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1130504671472320532) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 7969741127546529169444) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044238822162438) (lf 12215148598) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 139650057355316) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 140754334187576) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 1107976775717486630) (lf 2072701) (lf 2072701))) (node (node (lf 12282355879) (lf 1008900880973979692) (lf 12282355879) (lf 12282355879)) (node (lf 1026930679425286276) (lf 7527082324569524437036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 74772159791112) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 1071957873766563896) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 9076770962947600744504) (lf 90119)) (node (lf 127005875364007) (lf 1135014320024813612) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 7527136367765052981292) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 7305793433487435923464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205138888510980100) (lf 3293509) (lf 1153056760375722092) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 1008918473160097859) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 9371909865326282195008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 8781388847497343172622) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222795) (lf 3424633) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 8855301925681393827856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1130537656821645332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1153012775078117412) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 13423108168) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 117659958689846) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1130522266879852612) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 7969876236634862157862) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8560262135479863541828) (lf 1597579)) (node (lf 127555698213000) (lf 918841538447507508) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 9003056017858387312648) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3539277) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 1144031961552699459) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 9298167931624653324364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584177088541573222) (lf 882783597659455502) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 98966515908636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 90168208523300) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135041812513980596) (lf 8560118002699601379364) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 120958896808084) (lf 16107044931) (lf 120958896808084) (lf 120958896808084)) (node (lf 8523341871) (lf 123158724870216) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652184) (lf 140754334302278) (lf 140752589652184) (lf 140752589652184)) (node (lf 14093884496544365527102) (lf 101160438923312) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 9002983994349209714758) (lf 10000343173)) (node (lf 59926403915789) (lf 918839882200670272) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 7379562419573154644020) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145161) (lf 972854491231944716) (lf 16175145161) (lf 16175145161))) (node (node (lf 112710479093899) (lf 3359067) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 100065222246416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 1130534357481406472) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 9002749779680795328532) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731932296) (lf 900799095143686160) (lf 9731932296) (lf 9731932296)) (node (lf 499763) (lf 112161729380396) (lf 499763) (lf 499763)) (node (lf 15034163414) (lf 1130533259983028262) (lf 15034163414) (lf 15034163414)) (node (lf 1144050111280365782) (lf 1153030367264423972) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 158336117374992) (lf 878307490923020316) (lf 158336117374992) (lf 158336117374992)) (node (lf 141300197728441) (lf 131955757547606) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131)) (node (lf 141304224686305) (lf 127550328799280) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 140753326932048) (lf 4764852231)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 9371846809433940754486) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 9076770938758344933388) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582788) (lf 3342697) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025301) (lf 7084324422609508073488) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1130504671069667342) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488242360368) (lf 7305658333195195957270) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516339626131) (lf 1144021517400522768) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 138550143057966) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 138005219033136) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825560) (lf 9003056033251550101540) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15369412773) (lf 783720897659125804) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 7896071240443822080028) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 630578719991365640) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 140753461166128) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 1153056756886061112) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 864786796906020910) (lf 15637733541) (lf 15637733541)) (node (lf 15503794375) (lf 8265042159511796252716) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 1153029265873731592) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989885118226436) (lf 3227975) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 855780147877691534) (lf 1135019269370642508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 8855355999663247949896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 7969741115451901263886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1433743) (lf 3375485) (lf 1433743) (lf 1433743)) (node (lf 93696104730989123407757334) (lf 9371846788543219826704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 137998776008726) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679253) (lf 90165322580004) (lf 7852679253) (lf 7852679253))) (node (node (lf 963870385950048390) (lf 13690830915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 139650191573046) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 1130537660042870852) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 972868784883367974) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1089541) (lf 3309861) (lf 9076861041537218084932) (lf 1089541)) (node (lf 3154468875) (lf 1080962877555081268) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852101) (lf 7896071250339426730030) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 639588118269378572) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 1144037461594194016) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040648847) (lf 1130480481410842632) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541540398) (lf 8560262105793049591822) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 44533509398541) (lf 13087408144) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 112160655638556) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1130533259848810532) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 8560172045895129923620) (lf 7986896983) (lf 7986896983))) (node (node (lf 12751913102) (lf 16913031292) (lf 12751913102) (lf 12751913102)) (node (lf 17114341567) (lf 13690896460) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 138004682096720) (lf 876645) (lf 876645)) (node (lf 140204310388927) (lf 1107986671322202160) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 9076861042636729712710) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 963875884313002048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502125705) (lf 918833285667848244) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261412394) (lf 1098955282677366796) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 9664364560) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078755400) (lf 1130493675819008012) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 9002893894868871446548) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 89619862028304) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 778333) (lf 140754334040102) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 1071946878650286116) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368227) (lf 918841536836894748) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 138553498501216) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 1157564759124345056) (lf 135247849717808) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 140753998102608) (lf 9597689991)) (node (lf 26941189316623) (lf 109964249694280) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 9371954895824997842998) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630988) (lf 9076861010750892507148) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961448974183116652550) (lf 3162479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 8855211853688846254096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1130522263255973902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 1044917583902015510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 98966516703378) (lf 13087506460) (lf 98966516703378) (lf 98966516703378)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 138001057972280) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1153051257985663012) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 878307491996762156) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 918820091528314908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 7305586267904576503816) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 7305793459875714990136) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 9076689904751377694788) (lf 1335429)) (node (lf 12416491657) (lf 918841538044854318) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 972852292208951304) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 3408201) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 123151745450051) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 8265105225299742343240) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 972855590743572494) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175854093) (lf 3473789) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 1134986279256752144) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1130538756467507222) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 1071946878650023972) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286173) (lf 1597524) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 117660629778496) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 138001997496390) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131196) (lf 8781623047872106397734) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1062958370958999622) (lf 4630585349)) (node (lf 15772000427) (lf 963870381587324982) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 8855337970971087274030) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161893) (lf 8559955859918876213260) (lf 7584161893) (lf 7584161893))) (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 1135039060579942512) (lf 3691421747) (lf 3691421747)) (node (lf 15973531790) (lf 137997836484616) (lf 15973531790) (lf 15973531790)) (node (lf 140203907735783) (lf 1153040261392826382) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436219409) (lf 774708755769425936) (lf 5436219409) (lf 5436219409)) (node (lf 4362543157) (lf 131951865233436) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 140754334023716) (lf 5973401673) (lf 5973401673)) (node (lf 8523800631) (lf 9076680879959936892964) (lf 8523800631) (lf 8523800631))) (node (node (lf 12751913102) (lf 774708756574732316) (lf 12751913102) (lf 12751913102)) (node (lf 1564847) (lf 138552156323916) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1130531064315183192) (lf 876647) (lf 876647)) (node (lf 1153061709118554302) (lf 972885277557686320) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13221798021) (lf 3195187) (lf 1098997064119550032) (lf 13221798021)) (node (lf 130304812884133) (lf 1008913531800387648) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 9372080995515052818484) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 891789697402585100) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 138548129792016) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078722576) (lf 1130512367516958732) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856913457) (lf 9003056024455457079316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 100067235512366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 16844980272) (lf 778323) (lf 778323)) (node (lf 7986913337) (lf 8560262117887677497380) (lf 7986913337) (lf 7986913337))) (node (node (lf 10773132750418740527108) (lf 1080953531236483100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 140754334613612) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 1098997064119550000) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 9076897081329353392216) (lf 10134610055)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 6125057700878335901710) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956875) (lf 3375473) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424645268) (lf 8855220860888101011472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 140754333843470) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663541480) (lf 7231871364596804927524) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 123157382692916) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 1130534360702631992) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 972868784883105830) (lf 2089211) (lf 2089211))) (node (node (lf 10847144912193109418018) (lf 918841537910636588) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026932878649893058) (lf 8855220876281263800364) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 7305658325498614562824) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 7969885253729721565240) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1062957271447371844) (lf 1335431)) (node (lf 101166211170440) (lf 1135002771931029550) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1107960283043332104) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3391821) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622097) (lf 1008923970718318659) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464516) (lf 9298239987019668127816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 140747018207246) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 135802505322663) (lf 9298239956233342550032) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1130504672546062372) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908754148) (lf 7231952429390097743908) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 121506572181645) (lf 15033720928) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 139650862661696) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1130533262130511942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 9076843010646034153510) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 140750776565830) (lf 2483200005)) (node (lf 24741897609229) (lf 1144014371850010678) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9371909855430677545006) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 9002749775282748817420) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720907) (lf 3424599) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 85771570872336) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 137997836746760) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 738671705970737172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724123619464) (lf 878300893047848976) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 1130512369261789222) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 8560181053094384680996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6510092305) (lf 878297595318222876) (lf 6510092305) (lf 6510092305)) (node (lf 4362575929) (lf 16107044948) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 1130538760896692312) (lf 1892581) (lf 1892581)) (node (lf 141304359002305) (lf 1044943972181000240) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 1108013059601662032) (lf 2617319431)) (node (lf 1062952877763674276) (lf 1135012670153392192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 7896107283534492270646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 1071933684510752780) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 8855139796094808195088) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130534357749841932) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 738672805482364950) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004465157) (lf 1134986279256612880) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 11677630510) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 138004547862576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597337) (lf 9076770951952484466724) (lf 7852597337) (lf 7852597337))) (node (node (lf 12148121765) (lf 1135014318951071772) (lf 12148121765) (lf 12148121765)) (node (lf 1630403) (lf 7895990175650529263644) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1130538762775740532) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 1108013059601662000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 9076897090125446414440) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 1144024269602144328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 8855355995265201438784) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 7305649321597894688782) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187983) (lf 3506545) (lf 1187983) (lf 1187983)) (node (lf 65424767508519) (lf 8855256889685120040976) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1130511268542185492) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252047979033059334) (lf 12214362166) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4094009373) (lf 105565330604086) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 891820483057057819) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 140748628820006) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15503581351) (lf 1080958479508570156) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 810742496564248620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 972852292208689160) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1098979471933440056) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p38697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc03684d105ba242c4544adf95be467c7028fc31efa10fc09983d700da13442038b15a30a22a256fc147162a2b7c31c86e11c3e3e54731903d00be00c48dec3d72377101c04491b9911646de48587f6962b04dc24e8e1e95bf2c8457b8adf163e2c543b883a70f46160c38984ef123b247448f88b0a36746cc8da91af0dc204dc5908b0d163e150c58a8b190e261cd46ef51b59ac61d4c6b351b39b6246c63a98db2a35f10fc2128cbca35b08cc14751a3892e124424d86910bfa1bb412991a2a34b1ddc3d690e306da15b438485daa3470f7489b87770f5a468c2b680170052176487183870fb21694272854307f944de3e886cd070e44da8d1c3dd0bb61de42b684e3234a08d48d1804b07fa00b422591a780de12ca8d1d1a5046a0f742ed87790ada137c27187ad0c66468c8d383f504ae00b28d5c4ef2353245445ac9091169469e1ae83c907ba0ff400881b3067e063a84fc76f213d468e1ee85db0ef215b426f84e30fb216942a483dd234546961ee85db0ef215b426f84e304ba0e1c3ec85a50a92468e1fa84470966468608581050059467e7e687531f9d46761ee845522df012c1fe4257a2de088a129c49709221a442fe83dd0dda073412b82530bb61de48cf87ad2339467e3bc86cd214e46761b687090ad9466e3d486270fa21b341c3823304ba07348ccc5db0ef21c142b642dd87ae072c419888b03f61ce420442558bf61bb43c4869304aa125c24882dca32f114c324519580aa0ff28bbc7030e3d125648f886a84ab17ec37687890d26125412a87ad22ed464e1cf83c2a3231ce48c7c915120f1da43f6c7ed120d46361bb8780a31715d43bf518987aa0fb2201c3d70805461e41391859216222a8c1cb63230306ec592517f8392076a8bec1b917351e063b78780a2f704ac09b8e5aa2f301c404f449d824a04cc0988e44892b17ec37687890d26125424e82dc8eff1dbc3bf516f80f245e212ac2550dda17ec3c4916f0d2545e604084b2a2df1e2437687cf0b4244a42fd849505bb1c7c12dc77922dd095637685fb0f121a4c12a87cf0b0a45c212ac7ad0eee1bb42fd87890d2a1a4c8bc8495093a095412d85a50ada0db43ec870107920b7439051798f5a17ec37687890d2645de89385850fb2425c394517587aa178c21883eca2e717ec38f51718b4a1f3a8b7c7010ad945b616885e5007e07728b5c14d02d91e6e1dd87b681c7038c00980e68aa70e043368784891f1ddc1d787c50f6a189c1c585870f3619440ba44898912154c24751698afe459e333909ea2cb1ddc3e29163875e1eda8b0cb3503722e621e9c58b0f3505d63ba87990f361bfc2fd85da82df05bc00a817487a30f4c1ac83d0a2bf01541fc47e1801e1f843ef515d804602a40c7851f0ad9456e84c88cea2b3063c05281aea2af14848a551559fa63eac3ae8fde9f5f3ebc7d4875b1fb13ebe3b287591f5d454e1dc87b8a2a317dc1fb514f8bca076a3d9c3b50f65453628a8416a2970c8489651498c5a1bfc18c874c9f070b141b64f819f021d647c14f9b8eca1d6c7cd5147857a0c928a2c05502e1450e8a18ff91ff61d648005143a28641443ae905ea2871d943ad9058a2830e4c1b6513f829a063a3dcc7770f71219e4798866a27b0f740e68057005944ee2fe849707ed44e62fe849707fd44de119825ca26b237c477c90b11dd44ce302805707f544c64668886a25f2434414512d8dfe1d32418c14d00a60bac0b847e98fd220c2462c8f3118944ae3148631052144a62c2912788da1282892c1e10059448e143836ca2431ddc104862b0c5e1ee288fc1cf041144762c4881aa237043c14a511983c2097288bc5d10e41445608781b4a2271ddc36587b6a223073c3188208a21f0e2c1e7481191e62042476c90111d9443637f871ea2171dd43cd5109921a220a45dc91f117521064898840a20f426c46851059176247c48748c191ae2302881c7ed117d44062c690ff871206a287ec887119a20ba461c883121a230a847c58d211d43e62c790f88f671ddc3d950fb9106243447047678eda0bfc3b350f9872e06a287bc71506fa1e0a87ac6510d2923ee47d86e4a1e708cc14850f18c421922877c5bf0e9143b63138748a1d7244433487eb11f21ba247dc91d123e23da3f7c7ef11f543161bf90c4a1d31e94873d099121d43661bd90d8a1cb035c0d450e383a2074c1b650e182a600b286fc23304c5430e8618b0d054a304286ec4710ad9436e3ba83950d221e72858c76f216143663b785830e2a1e0a859c39d216520664898818a1af42fc1e150d583be0e3412e50d3821206d2868c1550365433e43b885992262162866c3e107c615b2865c53109ba13ca864c4dd0a0d427684e86e8a18f19a412650c58b0619a43c250c3854e0aac57450c18ede0cdc38a83c30f0242fe84d8876a17b13942b650bb866e2dba3fac7f51176141a85ccacb03722cb285bc1a9034a42d61c78170a1670adc18550b18b061e0a857c60107f942b641390ab921620ca43ec92907861fce3f9887ca1531e9c492884b91fa212a853c3b907561f42852c28311ee212648f8848a147053401650a183ca089284fc6e50f0a427647c909b9226244284cc91f1239425e1a09095870a0f22849c38d04bd424648e891f10e9423e06d881b872606a23f8c7f11035423672e8e450da6397a845c4730961) (ReplayFast.packedGroup 6 0xf7474cd08f07fd094e0eb845501363a64735908f0726094c12f83dd0c0a0ffa129ce6b0726423c1ee836b07fe18043ce82530b4a1af43e94e9983ae1154225845707ba025404d809d0ac23ab41ff85c30b7e18042e386051d323eac1c68eed1f193eae12f8265046a037a7c8c3b722293e3657d83430766380c0d98181005a2b8405282609ddb1ea477682211ef71d243a383210a493bb61a187470632149274cc09b07ba3ab41ff86050b8e18042df856108aa115c04a839304be09941b38ae10466067c17a81591dda0d9c74c81589ef33a6c0df8eef979e2ddc38c8bbc9d372e4c2618b989d3306041a14e039c06048409b8e9b1d321d4c74e4eed844208241908afa9d5b423c2c28e689d570d0439447ad8f5a0eac3664e6b8b4a39a68b081bf03762caa716c11f022a3912713c0a501bd075e2fe83dd0136075c1ff4e039bf2047c7558ea90ebe3ab2700c4ad0ad937e68cf8fc6962f048409681371c592bee8a181371f5e4552570c1d1046a00b256fc497122346e4046490580c246f2403c2ff03f51fae030803523791f9e3fb87dd8fba1f8e445849689c7007c2ed44d18c3a125e1eb840687ef0f741fb425787ae01b420442538b4a1f620ebc7e3093617f412a86ed04ae075c30f8649232e112422b82531c063f347278fc11fae1274018861900c21d7476c8fad04263dea129c7570eaa3ea47de8fc51c8e37fc109861900c204b40188ed91eed075e12b87e309a217f412a8fdd0eaa3f4c8ce869104ae134412a8fdd1f8e126c724812d028e075c1c68af883af095c2688e0107ba17f412a908f1fba356c7e3849b1c9204b43f187571f56051c1298ee91ef2017c30d86ed0d221f9c24b8491047a438c2ed862903ae15b2129c49709221a442e582530ada138c3848af9071a37c417a425789a2125c248849b0d220954376865d100e2bec56f85cb04a61de42ec85cb22f6051c84783e50ada136c271870909be1fac12e823504ae0f74016805507ea0bd420b8af9209639a482e8e271dae109c0cc8adc8fd745ec0a3836f071a0e1c57c87d90b4a14b4114832f0eda24143f588b312221e0458b8ae10afa13ba6f8c05502d92b7e2688afb100e17f41ee8ee91be237e456f4df187ba17f4774880715f639ac3048df09dd3073c31585da9cd71bb412a85fd0d22423c24d8491092e13443f1880715f639ac8bd823d03ae37e63148df184a6088a56fcadf1c2a01b46fc4adf80be01847c647e78f5a0f143e841d7828e0f740eb8e151bf2389c1eb81cb0eaa388c7cf8df10a020c140fd883b0fce224c20541d787ba2b7c0eb905d1f221d548288ee91f3e3bba774c1cb060a02140fd8e37a1561fda56fc02f006600c471b8adb82a205b20ebc3dd03ae3e341eb842701121fdc3ee888b081213e428084e502aa3ba20ebc3dd03963b6456f904b15b6075c3ee883303f60c147768f9f82aa144c27241d787ba1fdc413808903ae106479f805707f939ae1ee8e6b0c1218ac314856d19b636ac6a28d9d198600c4097806d1db3109c5904e6b8bb6073489b8e298eee15b257dc6ed0c3e17f432483f50892465c24d849709221a441ee8253226e1ddc3d6856d0b4a1f641c3825d21c608d42ed84e315f5201e24b86910bfa1bb47ef84970d2217f4376880720792b7e82587552081201e24d83870792201c1b58e28900f0e1c1e4804b092e124424d83dd21c639aa3f1c4d1092e124424d86910bfa1bb456f90470fc6173c304861f0c5618a47cf904d100e40f47ef8ed89fd305442b64fdf8f5a3fa43e74ed9870e012c6e483dd079239ae2b681b302aa01c401682351c53085c12e480787ae01b482f81371cd638a4018842723751f8e12a83dd0bfa126c2688adf0dda1a442488497208e423c23b823d04a644dc3bb87ad0ada1f8c8d290e306ce08d42ed84e3100e192422483f515f712cc085802c95f32b6c57d871315f12b6e38a8717162d201e82f8e6b20fe3da409b803b0bde201c0258055028e0bd476c819905ae2b6a403d05f07ba0ff40168411209a12cc03c806f1f3e3f7c71447e38ada08f41c683870fb216948cb905f1cd641fc7b48137039200ec2f781db10561f8c40380bd03323b6402a815102e5411e1ee919aa07b1f647f4d19d0b493f7e0e4842700be076c7e1c0891ccf20a457fc90d0ff12b7e37683dd0bfa1a4424d8491092e466c2688fdf1ca23f3c30f8649025a465c22b8fd9028e16742d28ad289a3125c248849b0d2217f41ee823d04aa1bb48cd91a30c1218ac31484d115fe2b7c7f4875f233a3f6256fcaff15be17843af8e67233a4162733c04b07ba399c20c83fc9ccf1b848ce85a51cce1f6409783bd0c760ad44718851920221427ccc63b03f22c6e85588de95bf41ac56f86e120d6012c1ee919d07fa169483b859d013a2c6a57fc7530eb22b7c57f87590ea6012c1ee919d07fa169482b90471f3210643ec86e100da0ef415a82dd1f2b242c4264affa33a3f5a56fcadf233e04b47274adf826e04ac73044d18c5218ac30484970922126c847869108ee0f94376869f028e1b2436387d10f9e16642d2852d236615b426d8adf0ea6134424e8e03026e3872268c7530c6613447018e1d0dc22bfa268c7530c66134457f86390dc23e4c730903b00be00c4590c2dd236e022257fcb210e6e089c19f8afe89a31d4c8cf8fc11ef6)) (q (ReplayFast.packedGroup 6 0x125624a81211cae398a751c10321c20db2750c5bf0b821b32731cea11d461d7c7524e579cae1d943b08eb29caf3abc3b18eb89ca30eb40da4e4985061dc48544e398a762cc2701c87311cd20a63ee88de892b125482e90510ec63fea24ac49520ae1d847fc44958eca1d7c7ff40a788aa112c22b83dd013610640538e03092a068c0d4858d22723f7c1ff85dd0c0a3bb40edc12b22f638f472c8e571cba183c0e483d70dba090c31d88e111be243448588291116076c0ec8001059210240b884fd029a38e224ace69075a0f3c84b83c9067e1254095917b1cb21d7c3ac8e611cc6180437f8721208e1e243e4908d233512567348fc71f8a3bb43ac86011f9e1bfc39090470f121f2424a919a9c0704b409b8e491c8e380c73483ad079e425c1e4833f0ebe1d647278e510c021bfc39090470f12393472586d11fa5380e0d4858d1c053f4e7248e6923360eb437986f907920cfc3af87591c9e39447d5c6ff208d380e09681371c8e39247ef8e029d2b0eb484b81b31c5f05340b84b17962e04b409b8e2d9c92391c701c75f1c9d2c5e776812b22f639643af8e608f5f2c5c7168e2f02563a52053c1d708aa115c04a809b013a029c1b283dd075a39a48a183b30776380c05280e10f5e00b2701c3dd1fa6069c7d58e03036205348ae802c9f570f743008fdf018e00b40b383431f561c927e9c3dd09320ffc7ef85c30b7e1d2470140a783ae1154225845707ba025404d809d22c2029a7e5c0a501c1029e1ee80a7079e39a48a18fcb0aca069c0d981b5029a02940164fcb9fd20f3c8a183dd1f95029e1ee80a722863a6c7f48fcb81c23f4c0164e9b8eee1dd43e940a7a12e0f2419f80a71d3641bc87480e11fbe008c01280a51c061d2c3bb8fcaa1d3425c1ee83f30932069c0b88029029e0db43bb87750ef21dec3e785db0d721bca837c0dd0046456274dce9b01ba3fa605281b49d373a6c0b881a70ac2159429190e31f970db438382c69d37008c27080e10932069c0a68524814f0f741b581d1014e00b407080dd0f5f124c24c8fe9034d1d3e37f87248e971d2c2e5874e892b3f247e586d11f8d075e22a844b08ae0f7404a809b013a075c3d783871d360eb41e790970792085c19f849521d244dc8b3825f15c237e483750e9a1d206ec266915522ce097c1198b31230214ec1518fc4a2ab133436783dd04ba09941b58ae10ca608cc2fe8df92302467c15186930f123bb2874c6cf07ba455412e826506d62b8432982330bfa37e45b182a3233e1a4c8748bb2a2ab0f748b3915504be124c24c836b1f822b828cfc4911f8143a63c484c51dd912561c383ad079e467c8b3913704ba08ac119919b0d121f243e190e916c62f445e78b3516ee2e243b883a703220e0c86c82b706ae125448750e9a30206ec5978b39164e2ca459d85730ede43dc1d187370b2a43a28cfc3dd0de6097c5708df920de466e5e681bb166d459e1ee91618bfa126c1ff51559c4e06d289bd08f07ba06a489c83ff0c0a0992835c1cf207b18bc1044e9b8f5e115404d809d1d363f762c285a49f5b08441484fab8dfe2bea74dc3871d361692776cfcd1f8e1d7c7e24e9b87ba162412991390c0a3eaa3d7c4550f5e075c2258e999bf216923d7c09b012a112c3d781d71bf3158c25847af9cd20e4c847914307ba06a40d38eed018a00b40a683ff0bfa06cc1b1825e83af11541ee809b03ae17043d78df91d3239a26fcc3dd04a63a64735425387ba094a3d7c1d70ca2195c1c38fac84a716141ff41d788aa112c22b80950136075c6fc86270f5e0e1c1e88253079e085c19f83af04be09743a4849b20791ebe2d5869f07ba39a48a1908f07263f7c3d7836706c62b8411991371dda15bc2c781b32272053417a86f91d362f345d98bcf098a199c8334e9b837e2e4c5ce8e9b16b22db45cd876f06fa0a8c8b347af8726423c1ee87af22720ffc302825e8f5f0e4c847862707ba06a40d3906b018a0ecc3d7802d029a054481e85250ea137e622a81d70b560f7404a809b1bf23ebc7ee8e69076641ac8a1c99f037e260289bc36306ba2b841298e6920df412c0d34fdd88aa16ac22583dd012a026c7d78e69211e0e4c0d481a7018a3f7c7ee906b0052438c2b48523031e06ca835c393035203140d3802d209705340d94fdd86ca1e641dd8e691fba06fc4cf802d02ce41ac8254fdd96fe3a6c5cf873720dd3ebe1c38ead875a0f3a6fcc45503ae16ac22b809b1bf23ebc1ee809b070e0f4410b8eac9f5f0f7473483931dda3ab689c825e9bf315941ee836304661ed41298ead22720ffc2df86f90d99094e1ae8363079d075e22a845707ba025404d809d03ae094c1c38faf06c62b8411990970792085c19f8fdd211e3f7c81e90471bf243462c485a4a0ff24a4438c35710fe21c2835c4e10a454136185892310c324244304df9836605340c181a70b1e41ac3e1904b20fe41345d88b611bf22f1a826c5350e72413283fcb8316ae2e2c6fcc4c5054637e2835d04b20d614d482690778e721cd45c7506b97622dd45c38bbb1796130c38b873720d5413682c81371fb1412e5e28bbd17122f3c5bb85310e321ce483b50478c4e1ea43a4503d87ba170c1ff4fdf87ba18041ff4fdd870e09941ee8ae106d60d8c7d58fd3892612647e0d0d10ad93ebe129838703ae3eb612f82171f1b0eb41e44eed8c0a) (q (ReplayFast.packedGroup 6 0x174787808d0ff220043fb890d10e6242c44188f5102647ec2dc82e902fa13e48fa8417006e4772174c6ff1a5205240a58ec323fa42f428d856d0cb20db4174878d0e4142f637f83df08e642f28fdc64b1ea63d4437f8f550c4647ec27c817ea3fb1e2c38f51fb8e8e1e7c3d48f4f0da61a9a8fac62307be13e4298841707de47762248f2a8017188c1ef844d082e145c28a8ee51ea601748f987f910021ffc3fb890d10e6233448588d911ea20ec409800b1df6184e0e5861b060a07ea005c62307be113420b85151ea6145c772800b06020032005c62307be113420b85151ea6145c77284f9001600361098f22801701743ab817d1ea23d54006800b0bea192436786ef1e9e193430986a70e5a16f216ecf4d1e963cec8ee8f4b00c247c404487ff119a20ec16e82f923da3bec312880110e622541eb91f51dca42347a991fb0c2a3d3c7aa87a90dde07f41eb86cd0ba2101427c8746a3f73d2c8f88904a3ef0f0419c51ef80aa47ba8fac06123e202243ff88cd10760b7417c91ed1df6200443988f523ea3d4c30c8904a3db072c30e81fa85bb01848f88089100221cc47a889507ae020c16e8ee5211a3d4c8fb916685bb1ffc4668855100221cc47a87f9121a220c46c87f712160b7479191db23d9459e2688efa85bb0f5c8fd8f530c320b743ab8efb1ea217d478783c10c4a073c787820904ce0acc15686cf0cd619248b383ed1e5547ee1eb862123ea146477d874b0e9a072c30e86fb0b7a19347a791f98f523d528fbc625039e0f5c10482671e1e3d548fb86151e9e1ea43a584f9080947de1eb840909f21d2c3cf87a91e9e193436986a8a3eb18940e783210a3208243a582670f3e3c3c7aa87a91e9e193436986150d5147ce04491f1805e00dc79583dd0bee47be22983fca3bb3cec7a491d51e4647748f6c2131df547768ee8f3aa3d71bbc7aa51e984de07e28eac06107ae1d743b1808d1eaa3d4c7a888010ffe188437f8873119a225441d91e51df6479c19091d51dc9479e1eb874d208e13e47a78615081147961eb81cb0c3a07ec20482f909f21d328eec06123b9244679d8f4900c23d4c48891d2a3c7242c3fb808ca3c31ea430e81cb07ae411c3a585d109f21b34204826723bf224c8e381f8a3bb02348edc80123b321cc44a84d0a3af3cec7a483d723ab13f420251d387ae186427d8408a3a345ec87451cf877606ca71ac3b31c6942be0088021215d47368968f50a2f745ec41e51cb85ce05c28e4c14b1d85471e466883aa38b072c20f83d50c761b3c3688f4f1eaa43a441a883d121a21cc46c8883112a0fb4204908d0cbe13e47a985bd0c4e1ea437d8746a1d3072c0fd90e903f20be47a982670c4e1ea482391c38ba21b3256fc07d1df601fc79d861d00e237d421580771d02016408c8adea383144c2b651bf91ea1aaa8ded18511bd46ee03e8efb00fe3cec30e80771d02000c00080eaa36704c478745bb8b7616dc8d2c27103f1468e34a919f8ba21c7a8cdc3d50bda139c1f751679e1e37d420c844908a63cec03091671e9e18540988adea2f721cc44a8496a2df0b540b251679bea01841ee8f0f039e0a34740811b011a200443988951bea01841eb84051e9213ec7a991670dfe45b63b18f50a2cf1d2436285daa2c30f7c225916ea2bb1bfc30085daa2b313a41f7515587aa01ac20f8501211a42a40be51438a9a10342a351378c02467288ac3dd215d444e02e817d000a022a874c3051d45438601a80311c7942d61eb840902f642a617b8890a11b18642808408a0df2394045905d919a1ffa195c62d00ea105a194c32906c20caa7ffc04502763f2a7fdc06302f53f4e03180a1001d3de60e4916c9d47072c7514eed831e005407f809e81d7072c13781f901d63b2641b8eb99202202a755c517082d3a960e581f91c6e022a751c61100d207ea722c1cb02960bf40fd817d10720bde479881485e70bdc1ad82f29c5b10342914c838772444a5ffc565076a1ed258bc46d09651ca60a6816a8e471ca42e187228d3b008c06390b68d331a742e08698908f161c3e385a890871dbc2bf80b50aa619b43d7c24d09d7245c24ac8fd1085075e38a87171905068643f8846814f029c0eb84550896115c04a809b013a10643d784950341076e190831904410686734838f072e450c1af835907ba06cc0da8b1703b60684052802d01c2124c7e041db9cd20f740d2858d22720ffc2ee86010c0a076c275812d1ef2393a275ce451d923f147e68fc91e1e13ac16b824717fd2c5e0a690b483b704ac0ed449586b20e2c1c4849507a206d408280dd162e1804755449587120e141c583c709292bee32886cc892b2bec7168495162e39ae05280dc9cc31bfc3904e2d8dfe180439047af814e075c22a8457013602743d785a504a6180458b47af9c5a039e1ac81b4814f075c22a844b08ae025404d809d014e1ebc10b8ea301cd39660c081531c6b0bd41a14e2d814a3f7407040e788323f7486883dd1cd6039c12991390bba1804716812d02563bb2716ce2d03b704dc0ed8e591c7a397471a8e61048613ac5a44ea38f5e16ac1e287c5067e16940d985610aca094c87185c30b7e17043a48523031e008c0a9836d222a08ea3d7c3dd0b4a15942c4858504a6039c2e385bf0c0a1ebc57d82211cc606cc1908209050e3a8a731c3b3076e082272bc3b10645) (ReplayFast.packedGroup 6 0x19443298f4f04e22b0c8538290a46b48d477282151df648dc92248879e7648e492188871dc947963ab8f50910f38f479183d7042a3bec03692450c7e116422b86451e923cac3b1875d1ea23d547a986ff2492221c44088cd121620ec44591e4a49300f41f68483240a3d32922ce3d248a2b2a923c389034549167878097248a3a040d68f231e1e0f045c883c9212e0e24596872903323b0a922c61d00da02840755243a46a3cea920c6210b75395e72b83b106ce0a3a0bfc8f3102a05fa91fd185081148d603581771e460f5c10a8efb0396187417e81fb107a21cc44a840909fa3d2422c8f0f1e462e0491a83c1172148e691c8f3a801b220c486806d001948f63ab8f52a473085491c523b83f20acc7cacf95106548e677d861d00da072c7918f0f246e11647a4875d0ec63d4c7aa8f510dfe48e48f681f905f209c48238f4ea4731874036917aa46f3c8c78783c11df62b2c5c8813b1d0209bc5ad83ab07920d74147523587520c8c1ad83c8a4671d747a45231a3d63d3a917c90b1025002e8d9800aa45b0bf40fd522b8ace148a90cc3dd00a248628e9d1d3238e201a914c46d0969201e0e58806a3ff0bfc17e91ff1ea5489e3268670a44b13e43a55223829605f2910c04d21453aae31183df1d5548261ef92089d571134755521f87be17dc028844907f948761eb8305211a47b48e3d1c71125486e02f808aa433126c1fd52158932124c2b6520f8bee483a908c51b0ad9482e28c818ea3b7476c8f8808aa3fb18741eb82f9063247b4772883d09fa21cc44a8408a29b13b47a84add87be1884226914c8f273d3c16ec615092d002e7a582dd00151ab68dc808c8a8b018424b431f80c2474a16ec5b50b5a15143c9831f1ea6177416e85450d5a2b747a451e384ce0be41044b218f121f4218fc5ad0a8a16d418f87939df6017c90a431f85ba0ba40e785dd05ba151431183df1a5219242248f2b0bda3d4437f85db0ca2194c3c9831b22221d241dc92050f6d0c6e18d831f06d91e4e2ee87930e3d1ab6311844d23c5151679d8061011a16b43f342dd8bba16d42d68f4d0bce17a47a88f2b05ba15147a486ad1ea62c8402f8add1df52c8690587ff119a20ec56e92111df52b76109875d1e451ab631183dd0892105c3248f4d1a521bfc290851b1dca017490588010ffe21cc46688f51076244477d81fb05f21d243568f0e92231bfc1ee81cf22ba11cc359856d23fa1bd22a2c44907ba0ff48a8805108da12942c2854c85bb16b479d806105ba18943108efb1ea624448f88b2085bb01847a685e91e56179c7a885dd0b6616b42a28f49011a2004439889523a63d4c37f85b30b5a20043ff8873119a225441d840923ca13e427e82dd1df5151603083dd010647c4229886901120ff48a88ec3100201444398e3d112a102427c85450b0a06940cc814715b9485e48688d90b79479e00180ee855b0b9c392400d911a1342005cf4b00160ab40068f5323ce3c8c1098efb0396017c30d9215a4161ffc466883b242148360e5805f100f186c40351e7a3ce3d2400685bb8eba3d4a047c6510d2d02360468001011d00368f38f490c4617cc0068efb00be482c3fc88010ffe243443988cd110623d441d920d1e461d3c79584490c921b3c3758f4f1e1e185c2dd82710d55483e2248648801b00348f38f49241b17cc3b18f55240a3d428f7c3d5006e0fba8f3c623089a17cc8f142ad9e960ab400551e385d21922434c3dd23dd0ab679d8061055a3c8c1098efb0396187443491ed03f20be48ea91f1122218847aa86f123c2483a8eac61d120921a603091e310650ab603091d51e9247c4044880110e622548b3806123aa3d248f880890ffe233442a8869100221cc44a87f9121a220c1eb85f3039e189490682f9066a08241338f0f055a0acc11e86cf232e3cac1f684770d2e17443288f4f0c2a10247aa873923ce3d4a906c62523e20f5c2f982e9232e3cac1f68477241a3d4c3ab8f511eaa1e248cfd19f0d25483631282e91e1e47c490652138a3244fa906c3d70be6465c79583ef1eaa48147a8871723ed481637f91f58f121c7a174c6f11ea90b763a683211dc9002e7a58f4d05ba002c7a482e91df6017c8fa8f23240a482a900d20104e23d3a902c7ff119a20ec3fc890d1106481490684491e560f5401b83ef07da466c274874f09063d447618f531c7a0b9c182804d1c5e3b92906c05f0396188c9068f530c3648460fc9201241f3d3c1388f0ea41b017c0e5874f1e5617dc3248f0f1eaa1bbc7a7861723491ab6367879f0d7a3d3c32682710d591d3e1ea874ea4170f7c0449209805e00dc7958449240f17dc1fe520580be072c3ff88cd1076480e0fd81f50c2e48047a7474f806e0fbc8cd84e90e9e3d441738ec2a40312bc740826f1e1d47d60058f4900be02343fc890d11061ffc466883b00be1d743b18f551ea63d4437f85f523f60be417e91f523ff148477251fb8396188c0fd86171e9e1bbc3d4864923bb10343a342e9801a073c7a682e923ba44428fac62307be105c3a684490dfe3cac3c68f50a3bb3d340058f490c460f7c694875d0ec63d547a98f510bea1bfc82385db047211cc32d50bd895e051257fcaff11051e3601b919a8e9f00dc8cd8f510bea1d3a174c2f900163d240e7862307be1d743b18f551ea63d44190831b063e17d437f8ee50bb6)))) (q (q (ReplayFast.packedGroup 6 0x2ec15d8df51df63c8c787806d07ae001420c8f4b1dca0bf40bf8835106620dc486890b1202220c407886510160ba42ee85f70bea17cc7958f511e9a002c7618653022205ec740874f84de03ca0bdc13b1c7a0f0401e848306721c5c1f8400b8bea3d442fb8f2b02f6010400542e981763bec0368f231dca05fc41e8873112a18741eb82e90ce73d4c280840a85d302ec77d806d1e463c3c772817f1066242c426800508323d2c310864905d23a04137811f0ce31b3c1e082b285d3001420c8f4b0c42192405d8efb00da3c8c7878ee502fe20cc4858865109a0bf415d8df50b62194c76182e91e5644dc7a882d523ed0ba67728f2301760aec6fa800508323d2c77d8f0f00da05fc419890b109a188432485b10ca60ba22d8c6cf022204ec71e83c105660ad4138824524723d3a174cf4b0c4202ec77d806d1e463b940bf8835121a203c30e8ec31c8a01040a584f9246e493a15dc083043d02ee7a582bb1e9202ec030874e857700147a5842b0e9d02ee7878f4b1e460ba48ed8f53017602f62fa91e481773d2c00282151bea108479583dd1e96001420c8625042a37d48f886490d9e073c79183fd22a2014423b8e3d024e02143fc87ff121a2334475880510ae21541e082b323c61d5c3678d271a4a3d5437886ef1e9a3d3c32682450ce219cc15880bd01760ad42d885b5070609cc13590b100120cdc48782bb10d7247c4358356a3b7001420c916f8a3215223a7c2151be90ba67878f4b042a3d2c31281cf000a10646fa842123e23cac1ee85f7232e1b3c09880850ffe1fdc466890b10aa204c1fe886900a238f43a782f90412099c174924905611d3e7728ec30296001420c8087910e05f2005c14b22dd00167a5800b000a476c03d8e8100ea37d403f8ee501023bec02c8f0f23d23d2408d8087011a0c143fc87ff1ea6243446688831076261c2d686170e9e3d3c79591eb23ad47a6787844d0396188c08d826f23e61ffc466883b130e07d430d861705f23d4c7a785150e961d3435e85c30c91476e03f8075010237d402c807b1d023bec7918ee505fa021c78751d78c46483a043c1cb023609bc0468e3703e900160058f4b000a087404351b3875e1f0c1e741c5a33a3caa043cf4b001637d40438efb1e7618740e291b31e1d46ee1c682f4a36701dc74080590236261c419890b0fee46ec04451679e9e45363268f4c930f072c8f441c5810e3b9479d8efb0c3a37d402c89871e9213f40e24e57826202320e2c3d70812222c48587f70389261e6fa91f100b2022c4008873112a261a56fc6ff0e8d261e02c8f3b010e459a11ccf531e9e47e43a541c5a36602320bdc5f70bea4534795408784260016002807300e201bc04a8efb1e463b9417e8e8117023c3c1378e5716b500167918f3b00b237d40bd8f49000a3bec0438ee515be3d22043c4fd047100166fa81c51e7637d40bd8f4900fa3b9427e80791d02021c0028ffb102a23cc3fe808c810f3cec6fa817b00fa3b9402c8087100221cc44a91d682f701640bd807d23b63bea0bdd1f11e46016477289871df63c8c77291f100b2004400e80791d02046404387fb02f62404411816d032e07041e08f0ea49f3d4416a84ed02c905ee31283d700b21fe440087f7121a21cc4858883112a204c8468f5302f6114c795925109f2493a928c80110e62254202c3d7080905ee761814b0c4a016492586ff04021d3427c817a84730f5c11c524f9d8648dc7a885ed09da0fba91bc5f50dfe1c9438f874d057a0e441764987811638dc0bf42398c3a48dc0bf41c580f23a0408d8f0e82ff0bf48f6400b9e96002c6fa8239038a087431183df08a2105c79189871e46188c1ef8451082e13e410a8efb1e1e47fc7728efb00d2072c08f8e81095e3d3c138861703f205fc41c51e1842a3bec034861b1c89194e023809e838b08e40058df51e96087479d8f23249e3b941eb8111042a3bec78781cb00da1874928809f08b2115c31f86471e92474c7a98653038a102444988cd107647b40fc82f904e23d3c8f08f54838b053477d806d1e1e13e40c782f923da20cc485881f10ca0f0419c82c90a6a071439446539e463bec7a491d31ea63cac30e806d03963c3c1eb8ec30082194c204888d1126243446688831076466c8f681f91ea20be4199833505461bfc5cd8b790e92494e1d790968ca73d247918efb23a63d4c03684f90ec63d4437f874d05f2194a0e2c19703894946022812b1c79493e03583d7042a3bec30e82fd23da20f44398895081213e427e8f4908b21522919c74d05f247660368653a3b247b211cc00b1bea3d2c3298239043a3c8a11cc62307be114420b8239130f14847a98eab246508e610e862307be11446948f23249e3d244c387630eba3d447a98f550bea1bfc32485db042a1bc437784731df63c3c7a7865b04e208e45ad524f88a22b747728f231ea60c0410a8329170146fe41e8f4f10e6185c13891bea3a701b48e951d9a3b220f2926c38704b9492e7618f231ea20bcc16a8b6e8ca7002c6fa8f4b043a194a924c2451e9949167618e3d03322cb40d285890a99490e1ee83fca4731bac7a65237a38e102291ad1ed100e0be49058f52a14f1024443c4f90a91194e79d88870bba3c8c10a8efb1e1e48d431f864708b2115c04e8f491e5624bc49585e90bda1d747a68f511eaa3d4c3c486ff0bb6) (ReplayFast.packedGroup 6 0xcfc0fe875317222d6c7a88f55054202f65d4854d0f8e1c8a005c05d000a0f5c2168b81062e0cfc0fe8f5317222d6c846829f0d59001605e8f4b23b616c402f81cb1e96002c31183df000a10641048ee500fe244420b92091d563d4c28e8f490c3610dc7958f0f22ce45dc40f81f8841319c42d88f4b00160f7c0028419060a3d4c2dd8f49086e3cac2fb83fd1e96002c00286710b620c147a985bb1e9210dc7958f0f0bee017c0e5862307be106420b92090a364654761814b22ce45dc04287f90ffe243446687df107607e42dc86171e9e12bc7408fd3041145de7a585f700160f7c00284191a5245da8b3c5b12402002a2ddc67105f216c402f81cb1e96002c311800508322b7428a807b0e9a1d2c74085c30c921af478785bb1e9e09bc30b81f88e9f01fc75546719e963c3c33885f71e5600dc2d8805f0396002c3a7807b1d02046c13781f5103f20cc48587f701091d3e0028f4b0ce217dc79584371e9216c402f81cb00162b7440f46718b62017c0e58f4b0016188c1ef8005083234a43a78f530c3607ec419890b0fee459c7a484371e5619c4772807f082e482428e808522ef046c0938e811c7a12ac028856d09320fea338c005086e3cac2d881cb00be186c0fd883911e6205400583df083213fc338516d823602128b3c5b10396017c3a7881f9ea6186c0fd8f4b23e220cc48587f70b62017c692474f800a10647a5800b0c4616c402f81cb12223b948b38f49086e3cac3a7807b1d0209bc0fa8833106e20e4485890111e61fdc4058815103d1d3e002841900163d2c31189111dca16c40e5874f102a23cc41c9202a2cf16c402f81cb00163d2c56e85bb00f645dc0fa491187be01fc2908416903f001421b8f2b0b62017c005874f00f63a0408d826f23ce02123a7cf4b0016188c1ef80050832105c27c867182fa46548e445bb906e240440585b100be3d2c0058add00f63a0408d874e8b633d2c77d8213017b16c47a48f23017a45b2004c069039609bc0fa883710722404479880b102a05f440f800901dd02f62d88f491e4616ec7a585f50dfe3d5405e8efb00163d2c311800508320f7c4888075082e148477280691e1e19243678f2323fe47ec3779167237d16c67a5800b122201d456e8f531e46479405e8efb1e96002c48880751d563b940348add1ea6188c002841907be105c27c8f230bea19248f088071e1e3b0c41986531216044442686710b6245de1378e80922302f410f4209a43e38f205ecf4b042a3c8c6fa80bd1bea3d242dd8f4900160f7c7a58005086e3cac20c8d290c46020420b91d70a3645b42fb81cf1222457433b9150817b3c3c7a5800b01023c8c56e8f53017a001420c8f4b0016188c3248f2301023aac772805d15ba3d4c180920907be105c27c82091d02046c04287f712162024409817d001203bc13a92308413001420c8f4b0016188c79180811d562b747a983df082e143c69484ab095e15b48f281cf1a52478c104828b050e454c7aa85a10f161c8c8bb87d3070a0db28f1cf550b421e2c8bb832707520ed43e9400b9e96478c6fa821d001519ce41b8901101603ca005cf3b0016478c6fa80731df618740388ee500b20f5c7a58f2302fe20f4439889523d63d248f486210ce547ae005801100423cec00284191e9610749038f2aa3d3002c8f18df51e463c3c0378e811e9647a47958091226e0ce47a88ec305e60b5408f8ac4a3d3002c8f18df500e63bec0388ee51e463cec30e805907ae05fc41e8873112a19cc00580591e76478c6fa80711dca01cc77d817f107a21cc47a889500de3a04137861d1e9647a42f98f4d23d63d3c8fc85c307ae0ba43a351eb8c9a1b4c35551e98016478c6fa80591e7601c477280731df605fc41e887311ea20d448688d900de3a04137861d0396007c01083d7000a10647a5864923d21bec37f8f510bda16f47aa91678dde1bc48b351e98d9e176c32586ab2461478e00580051e7610847958f4b083217dc01083fd80220ff205dc46d0ad9002e79d80051e96002c05d8f490856476e10e8df49c8b03bc693c90b101123c648088f081773d2c10e8f0f1e9637d403091f101761824312861f1df63d3c0e5827103f220cc48587f71a4b04c404240bb9bea3c3c0988f0f1bea3d2c002841908423cac2fb82131df618740e5864923e2018405d48eb9f2a0ac205dc0850ffe233441d88eb03f1002e79d800b1e463d247a59241000a10647a58f49083a3cac2fb86490d9e02ec77d8f0f0c3a01b4692812b1c7a48647a6923110cb187403681cb04e22192692cf231e1e0f04367886911d709c49184869839648ea005c00b1e75219632681f90d5620f443988f4867317dc43442bb87ba01441fe400b9e960aec2fa8f5100163c8c002841922de48f215dc0bb057637d477d8f0f0c3a01b40e5800508320ce4740885784de07e441b8901101603cc40fc111022e027c0228e3c867302ec15d8df500163bec7918f0f000a10647a58339029a011c329881f1066242c42685b10c9217342e7885581ea00b240fc06d24690ce605d82bb1bea002c77d8f231e1e01b400284191e963b0c8b78f5305fe201c419890b103e21344328855022216c432483c10b96187c19c8f4f0eae0b241388f551ea21c8415987890da63d3242ac09f008a38f41e0819902560702174c4f9081505ee3e085a88017)) (q (ReplayFast.packedGroup 6 0x3c3c002800b226e3d447aa87531ea6012c76184071dca052c01c82f91d4620e44798815010d00e6002860f07ae220c41a883d106620dc41c890d10e6242c48088f3101e225447a884d1016205401c82711e9e1ea4174874a80733b0c0a5800b11b2044415983bd06860b240798e81027638f401c819902c52366005804b000a183c1eb809f00de3a0446c8f4f08161abc7ccc4f922a523663d4874b09f23fea441c00b039607e41388f4f208e170c8ce47ab88da1292203c00b00e20c6428c809f0e96152c8fc87ab0f823d3c0da827101fa2d9211cc3ef1e923f4c77d8ec31e7608e42038ee48b77189c8bb4407800a183c1eb921d1e1e3d4c2038f510bc21bec7aa8f4f0f5216ec439883d1d4643a417c86cf0e9618ec27c923f11bd101e00591371e56010420346fb83961bea203c0050bc648747a9860f22f6101a11ccec31e92072c002860f1e1e08e47a885e10ea63d4c18c85190e9647e47a786fb84e21b5c7cc43ed963618ea11cc00b1e1e3d240e580050c1e0f5c89b8f2b0bc6010411c8409111a224c48688cd11b2220c472863b0dba3d547a683ed0bf61e2437d871e84733c3c0e580050c1e13e485a91ed03f20be439c8271047145ee32f8004a16b001481ec60f22f53f4e1f782110015197e307882887df0fbc32f4df58eca3d223f1c0050c1e1f8a1f7cf23000a3cec00583ef083e3cac89b8fd287df3c8c0028f3b0c1e0fbc772903d1e56178c85a8efb03961d6c7a988290c7645ec0fd82f9000a1d847a886ff1eaa14646fa90470b7e3d3c36891f51e9942d61f78ee51e4600140edceab000a18cc28c81db0c5e37d281ec00b226e115492543ef9e463b0c79d800b207a3bec0398ec3029605dc79180051e76183c81e8efb07de42d42808f530c5e45560e78e63035d0fbe0058ec31e4640f477d8f0f039e052c002860f07ae455422a83eea37b46f431d51558016478c09d9244a07b0014307800b243a46dc3b08f53107a3d44439913711ce3cac2f18041080f47147a686711ea90fbe79585e30082101c8aa8f530c5e40f41468f4f0dae18ec47088df121a242c441888b07de102427684f9239945561809154880f0be420388f3102a05e2203c0050c1e0f5c4488406a3c700143198221039e3c3c761814b1e46002c694809f2496012c79585e323c62e041808f530c5e1bfc81e8749051a0a2c19a8f4f0f6e2e4436b87c31751478e56582f903fa2d6c151863b02f248bc46f51e188da12c234ec58d0d39477e28b85489167244c45951db8f121c828ebc6d10c7545661ea85e322b1453601b808a8d5b0f5c8a6465fa1c23d221f6c00507aa178c1f685bd0c7611dc32586cf0cbe3d342fd86aca3930f541f751bf839607ea8dbc1cb0c2248b28d2c1cb05ba09f48ef51958c1e1f9a8bbc7a90e8d459e0898088a2a71e7c3a5513b80fa073c190903c8017002c7874df5800a1d848e646718bf648122ddc895000a12463078496801744ec6fa800b092200143198223000a110472b800522a613e42dd8f3b01020014220880110e619c4888826711ea239c31880050ebe3d447aa86ff208e1d247a7879f0c161b5c35485af0c7519c63388004a1c3438400245bb800a11041eb860f00c216ec2044671862e454a248d13b092200146fa800b0c66088c04080050882395c40088730ce2454e3ac8f528ce323d43384107820e00b28a6c4fd081144ee002800b21c31d9479150a7839646927e9c7611ea122fe281855f117e24244654f4b8c22261a755c75b1ea5380e2f1860b0dae18ea005c00b1e91204e0938088901301dc0da47ff921620cc75147df8c020ab2005c0050c6608a41118df500163b9403e831509220f7c31885172222105c133810f0832111c7408f2b00b6046c01b80f3011246dc40444919bea3cec0308005085a183c1eb85bb080d002e6fa805d000a18cc1148223001610642488081088e3cac1ea85e3006e022c3fc8801121a21cc44188e711ea0fb423b87df1ea6145433847df800a111c79585e30832183431d87530d9e1b7436b8f551ea23d347a785fb0ca21ab63c486928ce3073c0028317207a1d2c13386cb0f3e3d3c30586d70d5d124600584191bea017400286330452088c79d845f07ae183c2dd908d08123d4c27c862f062e1d34896874b0b861c147a885e10ce2001430783d70b76102427c83dd1a5201542a383ff04a615b4249849121c23d3404586dd0b632004701863a801737d400286330452088c00582f90d5a3cec1ef80810c62444420b826709f214542878f530fbe16c4761803302961ffc21c88131e5534963a98f50961f380c4004813800a14547a9860d0a1e13e41ef805d1a5204c404288010fee21cc48588f510263fec74084ab095e15b47a7913b0dae453435547ff80ba022c3fb890b0262204c7fd8e8102021cdc58745b1800a34a42d8873717591f7e36591528d5b017400283d70c1e10b42dd90a68ce33b0c019808b100221cc7aa88e70f5218ec36b8f4e8b770014216888b12161fdc72b45b98dba18ea104caff0115002e02e800b1d8600cc0a582091e760f7c0408631082e13e40be881511e61ff4692420980163b0c0a5803300ba0014216808b0fee242c40981788017002c79d80810c620f7c0028d29082e14542878f53041216c621c8f2b22be15341fec585017508260028b81067a) (q (ReplayFast.packedGroup 6 0xf443e6854b0e6a3d7a3c8c3c11e261d6c78d42d5865e2ea475283c10dc21b7c5c88ec51ed63d8c32887ad0792425c1c3879116de1a5416a85fb1ecd3a962a48f109d033c343708f3e9cc7001473186c122763a04212841b1eae3da479791370eae3d9a740cf3f0eb63d12731c32f1d02109420d8f131d8a3d5c79781c5226e3d8c1798f670dbe398a740c32f1e7a3c3479f8ec10dc210c4794913705e63d0c731c2d516f134a62a4832f1a520f047884e59877606d271ec32f00e200142ce8e3d0442247c6fa4e3d8a5a24444868bc50a6e2e9a71ac18f076606d26fac52d000a24346928ba69a533c44741800504423bf4488826f00ca12dc79e861f0c3a21a436786df1eb217cc3244d258876108c79f491f8c62105a489c121026e39e2488c623082d24360fd85a49217053472c49098c363b62043c06d010d24063178f7a91fb01dc77648f580be3a92479c76f22d11bee30886fa8b73177c2dc48e98c2a4692421c38110850956328825491cf3e6c7c048dd839e448246dc381218d236602d8f4a91af017c4c348d587ba4572466c06d2439232e1eb908c82ff01b40bf48c98392453a2a9c76f0aa5123e2479164918f17dc8cb48ad8b1a43923c3c76f0f0d07660e481d883bb07240ee419b8322066a1f4c3d507d10fae1ea83ea87e30f541f848a5866242ca0fac1cb03e910261eb840883f3072c0fc41f7839607da451c3b721a51e8e3b887a28f4b1dc43d247a18ee21e8244fc76f218921fe3b790f68f071dbc3c1440b87ae102a3c2c76f0f091e9e3b887a68da310d436840a390fe028a40ec87f1039226e46b88d490e7235c452480190e620023f2c8cd0fc9224e4668892913323f4451488b91fa226a406c8fd1019220e484889890b7242442d464f9226193a401c91310051f6e48987da90df244c44f484d923e213242ec91f10b92096479882490db240445648239202208a402c90d1009003e485800e8c9f23a432745bd91ba16f242bc8db0b79157e465855e909b231c2af48039192157a1abc86f06ad1f6e43683568147200c051400f8fb6003a3f2c7e5001d20f63c485fb234520ce2e8869485bb019c16e481580da47b218fc42b063d203e0e78e6290170f8c7cf44d180da13421e9c77507a51f8e1ee915e8f6f1ddc8b147b587ba4542385c7790e1508ee0e8823a8f631ddc3d8479d8eee1ed23cdc7770f6d07b60e681ec87f30f741fc43ff87ba0ffa32dc77b0cb51e663ba87988f2f1dd43cb47958eea1e5220bc3df082d0b1e0e982c689cb0f8c27247938eea1e721fdc38321610cae1ee83fa84cb18b448841db8eee1e6a07bc081222100e61ee91328017162c86d400980ce01b473b4005800a3cec01c806d1df60024005821103b63c8a002c00901ee00148ef8f4881ef002c2278f49000b002400287650eb21d7c7918f531ea214848a4400980123c8c0058ee5000a0cac03580f71e750986130835d04c913fe2b184b4865700e400580091e46001407bc0f70f263d2207bd0e10013002c1088ee51df61f8c4058f4900d200e400286110016002420c844b1e56178c78786fb1e9e18a43ac875f1ea63d447aa86ff0f524772004c80b1e92002c034803907be001430881cb1a5200241828f530656146c78780f71d0212ac257856d1e9e1b5c13881f9107a21cc47388f50d5616bc326863b1e9a10d4795804b227103de002800b00d200e403a86110396215a004c0690072202c7a484ff001601d41ef80051d463c3c41c88f3102a488c0be8ec30292011c04f80091d0212bc07b81011e9e00b413889749017002c034803907de3d4c18280051e1e3a8c41e883910e623cc47a8815101605f40a4814b1d86011c8e58d249017001400583ef1ea6113c03a83df0c2213e420b86291e9e1b5c13887350d5d1f8e0028f230fc637d227fc3df09fe002a3f1cee51df63c8c00280690072002c3c9c3ef1d5513fe27c84ff06563d4a368c04122b11446227807507be18a420b850f095215b42d0914287df113c1ef85150655076e002876503b63d22174c36106b238d20fdc563096507162fe921882c70b240b840399e76002c00280391e9210a43b287590ebe3c8c7a98f511eaa084437f8efb23fa058a01cc0391e76002c0028d29038a106420f8f2b07ba44dc8af8f510a9215342c287531ea6144405d41c58072071479d82e91df607ec79183ef1dca3d543f1890b11be3c3c002860f0df618ec7a786cf23a11aa6439883c880f1ea43a543ef8016011c0028071029a472c7a887531ea60c6490941fb838a001430783d70ec21d6c7a88f531eaa1bfc3388f4d03f63b948db883d10e6225447384090c7613e436885bb1e9d07ee0e2800b000a183c038814d0a3207ec2dd890b1e9e237c8eb42e980160ba41088f2285d307140028f3b0c1e1d843ad8f511ea63d541748893119a23943388f4d0b723c3a174c0050eb63d4c3b08f510dfe3d5430783d7081213e42dd879283f7072c1eb8833111607ec204823985f213e40c741c5801600142ee85e3038900e60028f3b1d860fbc7e98efb007210a43ac875f1ea63d447aa86ff02c60014214860f07ae0be418c8ee509fa488c854840882c700148238f4f1e1e021e0e5860f07ae1b5c13886fb03f216bc41e8873112a23d42048f990d5100e67e98efb07de3cec0028f490472106420f8f2b0c72) (ReplayFast.packedGroup 6 0x3dac12a8ec491e3019c30786e1092e223c8c288f111be3cec31d8f391e3e16bc2f0875b1dba3cd479b90d31e653b8e7898f0b1e12183c3ad8761092e44448c291328c97019c0028401039e106422d8f251eae3c443ad87610c1e1b847af8f5d1ec2125c31788d521a6223c3258f5b11e23b7271ec2d50d5e100471e4edd84ea1aaa16ecf651e4637d416e4ec99f2244ea71ec52d000a0274090859d121a2b4a357c00905aa10640028ec91dc638f476e85e31dca08443708f210eb61d847a28f431e8e18bc37f90d30e8e1abc7a04ee5800a1b842f1800905aa106422786311dca08447924ee58eb61d847af8f5d1ec21bfc86987471eb61abe3cf860b04ea1abc89a863a9dc73b24002812305aa02745688531159d3b8603180f29dbb3b7479f84591e793b7622784511ead3b2616a8ec91e1a113c7884ec99d92002273ec03d08fe39f2764c21504223c4c746c7651e113a267c88b629d0f16642a34e8188fa45d273ecf9f09a538f671e844f1dc538f679e844b1e5923a61da836c8fff12641ff43118622063a043c069236d002616a841900121164228863f043a021c77a8efd0ec61d747818f050ffe3c1a043c0871cf63a0c73f87630eba3a2474586ff2465021e03280871e7a38f47884087810e3b6479087630eba3d0c7408ee0810f3c3478491d30ec644847704009800a00247428eff1e26048c13788e90c2e186c7b28f69010e3a1403282f91d9139de38285ba91d342d477f4087880e3daa004c2d50832001400480871cee39e403486110dc223a473f88cd1d163b7474184551cfa178c79d86fb11be3a1c8558ea305f2101c7464edd8ebe3a243ff8e8c91d31064227844b1d0639f43ac875f0bc63a2c7448e8d0df6434c7434087800a0b541108009013a1064031808711d23bcc77c81230dc2183c24b918511be3cec77b84551dca13f456848e985aa106400286111dba23a47a586e1107642ac44988df09a23cec79e8ee388aa3ca2474c06308323c3446688e923b23b8478b82f9080e3c7276ec4190eb21d7c77091211e9620ec44984d11e863a067a387ffa1a612da043c419089e112c0438ef31dfa3bdc37087590ebe3c147818f070c5a1bfc86987471e021e7c30582750d5e44d479d40878c223d4430887590ebe44440438f4b2156237c79d863b1e6e3cd479c85dd0bbe18b489686ff1e620cf48ed40878c223c2c78d8f191e7618b489688df05f21ffa004c22105aa10640028edd1d0239d473b8e791cfe18443708009010e3a0c22a8e7d10523cea043c7590ebe3a2c7448e8d0632434c0438e869d03001416a82211dba027420c8ee31d023bcc77c81230dc2019c30784971e92461446f8f3b1dee115477291398a6a2b42899c8df1e753a0600284192266019430880951d020be489f90b51e1a3c4475f84d111d2115444691851e2e3c2c88488df0bc6010479d91c90db613b478e8f1504aa3c62740c611083246fc8ec90ab1d023cf446f84551e763ca2899c6110eb21d7c77090b5224301947868f191e3a23a48698f169dc301947a28e3d1e353b7604a8419089e112c76e8ee11cea3a0c3ac875f1d1645247444edd9dba3bf43ac875f1e0a45247814ee18c223b847a8cf111e5a2c6e7a586e116353b8630880650eb21d7c77085e3222218ec47088df221242ac3688f4b237e3afc7a88edea2231b543708f171e363c648698f1c9dc33b8479b91491e6943de24b86d5237943a646f90e5a30a1342870c585093d436e31d8f3b0bc21d9473e8e89226e3a0a776cb1509a500f601e8eeca1a71bfc2dd45ed8bda4722863d1bf238e1022858c4d30c7611dc8584ec99d9203ca862c5f7233942d60918672a1670e240d350b18bba0caa771cedd00ca3b8c71e8edea1530bf48ec508d857e05627fdc6ef0c912b7e3108ade9fa716340d24f9f90da221216ac2d503613e6e2fe87aa9e1f012c03a8f0e9f3301d44884f8180963dee2fb92429ec70ecc0db4f599a4615b27aac47f23110b5603882d5002a38d27a9d0fb1e752c6e58d8f3a9a4b3cec2f1804111c244248e442d580e2349448882d5000a085410e8ef51cf63c2479080651c7a106c78f85f7162e0caa7a8c2f9227d3d3e29a8ba49e933d247428e7f1cee1b846fa84d09e933d2426b88a9215646147a78f3f09a23bfa7a7cf4b1df200242484f4b80ca3d2a7a6c61103f13d2674086e11dfe18743394f3b8bc618ea797c629082d34962a48d249e1f105c2df92429a4b0b547878d249e57183c37084971beb2c5426b4d25800a37d469282111e5537d60028df51e7934960028d251bea3b92795cf251beb16746fa4f0f80e2001420b891f0c1218a43d6809f02223c3c7978f3b0ce63cac7414f3b9e563bf2797cf111e5716745d34f0f9e1e3cac3398e8308763a12795cefd08763bfa339c06504de19cc0fc4f238dc21b647b24f0f9e2210ec7894efba38e2052764cec903e93bb623f91749dcb00247418f111c7a3bf276cc0671c7934a669484d09d8b1b8436f8f629d87053471a4ec18ace12ca755c0bf00593a963e683d09cc716240d24d259a4a3cf42128f569c7b134430e826f1a53225435481f88f5b13fc2d247918f223cf420d8f2c8f2310bc2118f2885ab01c404f81111c7a050c6948071123e12dc31582151c6a053419780051cc62e9416a86bd0d822eb489d87911722))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c7b682611de209043a7917915d2413c025841b205d3d1e2888239017a116402291791de23a1e05e8511042a3e84832832f1fc205dc17e8329026e2b1a288d065017a086c10a8f6d1f42144475d813b1e8e3a1a7a4c3a9212d3d1e05e90c5047114468328511216a3f8205ed07d017a41927a2d1bd092d3d0e8c490fb0c7502f611c8761210644dc8178fe10a221b842188f3b11be02f4227904f16363b968728fa0963710c47f086e105ba39bc79d88df230a125c0338ee51d7502f605e8f6d163608347d04b1b9fc208e43b09083226e40bc28884310dc20b74737804516363aec7a0c06f1e4f04ec04f40bd8a223f8411c8761210644dc81784310dc23cec470912f210e3bd402181dd059202f2288c2391baa3c9c83e860b0c1e421c8408511209d3c9e83282391fc23c9c10a8fa10c3a185c82790810e9e12bc7788ebb00d20bf413781f49e4f20dc75c8f2704723f8430e8617209e42043a784af1de23aec13781231dc13cfe01d824122fd3cc679490869e57010416881dc9e0713e42054efd80d20bf48df4ef58472178c2f0902f226e420a772cef7041a3db22afc8b50abd20b606984a2847308e477e8f6c847308e48388fe103aa20b4772813b20ca39bc130803b04823bd482784231e06115c83e85e50dc223243078f25a25e238431d4f03a0e208e4772882d027607541308fe11cde09047814ef58096112c2578f7b1fc2419484086d920fa1bcc21d8c109dcb419475d882d20e216748388ef500ca3b9277ac23902223c9477a8f8120f93bd611c811120e23f8421d86e109ae22a48558f4b1de93c967f084190896115c8278f2b20f93c0e8328b450876108c83e904f1dc717dc8b0482da0ca20b411c8e87027606c2743d02f03aa3f8473782610946090423f8b46905b40bc11c811120e23f84743882d1cde04ec75d9065085e1674771900b07823c0c41081c69e3f22243f481dc9e07010c2f89109225e3cd40ee8edb059238ba771d02f20e241942178ee304223e82771cfe116363a2e10e907c905b3f8402185f1048245fc4179131105a462423f9064905b20b48384e87812e08e68388fe11d16413c77e8f6d047200bc0258047008a40bc76d8e6f083a13a41208f30847341c4745904f1dfa3a1c83e8239083210747bd902e847341c47718e8b209e3bf4743907d1eda08e42f885ef205e420c22b911484733a1c83e8f6d1e063c7c11c902f029a010c76d8f3511121fa40ee82d11e493c0e743907d1eda0b247814f3980da18748534f3589d24722781c071013e085422b8fa1205e010c0ee90e5104d08e60388f03106a223410a8fa100da187440a823908113c0e03891091e6a3c0c8174f358086472427481711db53c7e0388f0388ae027a743cf6d1d0e1794214860f1fc208447d090650dc243a431d4efd9e6a41c2745d0711fc23a2c017804b0092011c022902f1eda3b6c73784e9048220b47984e8b9dc641c47458ebb07be01c47f08efd1f4245e420c844b08a240bc83e90650bc61844370863b05ba23847379109014a3bdc3688f6d1db607348514efd9fc23bf410a906520fa12bc370843b0de604dc5864efd8422402c2288efc9d173b8c83880e922f2114483e8e8b1de93c06032826f0c2221a277acf011f413a2e20c8e8a9dc73b8c77a4f0184223a1a77aceff1de13b8e78f8e6f1de241c477a8ee31dcb3e8410882151e013b8e20c8f351eda3b94827844b08a240bc83e8ee30c223bda772c1ef1e6a3db430e8f0321ca087446f907d0bca18ec77290649deb3c7c77a8e6e9e6f011404f4f298c3e3fea764c2711d92413a793c2151f413c7e8388f1f1d763c9c7948f35842e086c7804f299e5201bc0578fe11eda09841208ae9105a40bc025809e9e6701241304f318be245fc87e91c89e5304ac7f04f279fc204ac20c8ef11fc23c9c7d08f292016085c10e8f6d20fa00ec12085e50c22232489788e10c763cb637090649e530cbc17e8329158d3c9e0578fe1041a3db4130824115813c9610e900a9e430a645604f1f81d206c2783d07f0f453a2e2258e8a9e0b0ce48174f038a5a05dc200852909fa3e84805832905fa2e1a780ce8720f93bfe0bb81b0905b10bc8324811902220b277ec76520f93be63b290709def010c2f2863b11c24424897918922fe11dc11e8ffe9deb0114776c06f013d3b963708fe09dc7419436a8ec9895e4202745d065205e3aec58d8fe09d0f1d9480541638086058c0ee4b1b8c222c6a742c75f21053a0e20c8447205e419436a8f3a9cff043c07b44a7883210fc488907c8947128c2b184a69cf7187403682711a5139d60e783df0c62043c356911e9c7b183c2128497111e461443688df216123c614688558c56447a357c14d10a91ab60c0802c85bb3d4c01e4179829605e2004c0091226001216ac06b0d5903ce317914a80130b7400482d5000a03cc73f86af1cea01ac20c821504223a1473d8e790c1e1b8441490da8d5f0b740798e7f00120b5420c8005042a08447428e7b1cf2183c37083c121b6238c42882b304ce44ec3ad8e8a81e7002416e82d508a23a142278e8304221d9473d40f18dc21b5478b400781e6001c07842dd8012084416e464b9dda125a16ec00502421abc033800905aa106410a8e3d0c96115477188f11e4e06c47648f690c321d5c24b8f67111e21b474384d705ba) (ReplayFast.packedGroup 6 0x3754359856d1dd21c0474247ff81021b3c00380bd1c56375448f86c109f2134c2b680f7115222bc28e82f9245e20048898ef0807309cc35586cf1fc202f47158031011200e43fd847710da134c8324039817a38ac01880890ff244bc3f58f6d041600e480584471df11fae2f28f3e8fc3181402b83fe8d571b3c05e8e2b205e10e401b85e301121fe43fd905d221244bc43688e523923cec307904f210e419481785e3017a38ac21c86330d563db4105900b0eca41c436784d70b32450a355d065017a38ac81780370d9e0774164871721061c8c3c587c70d561ed68a184648d5702040038dd5123e12a426b81650a7641c2353c00720fa1bbc843426b8c1e10b401a85e50b5d067611d836c814717442e08724800f4204003907d014639bc0ce826b1eda3f842dac5e50c161b5c7928f3e894f00c402d916684d74204003907d094e09aa2d9c14d05c605c2135c26b20e216d482e88e5033a028c7379081000e41f430580bd1c563cec31d902f0bba419402b88110b66413a135c5b50fee42ac84080bd1c5609ac7d0805f05163f82135c00720fa1d9413545b5833a028c73780bd1c560496092808c8b673a0c92145b1892e413a2d7c5b1011111ae3028057248509ce05e81491c55067605e8e2b000e052483e41658a1e15b2051c00720fa02f471580a3029310fc83240ef82ca0772051d081000e41f430580bd1c56028c7b685e51fc21b5c31d88e520ba395a051c0ef017a38ac0518ebb00b6022c0518ebb2102001c83e860b0fee417447788e51fc21b5c31d85af1db9028e051804f033a413c05280ef1fc24204003907d20ca1b5403d860b017a38ac09a86f3161a103458c814920e23a0c472905d0112017402f8ef11cea3e820a4c1350daa02343fd886d0a6a135a051c04f033a413c1ef81cd00f6029401680e901de02bc840800720fa182c05e8e2b1baa04448328fe10daa023482e88e51e7618ec81785dd0146017477881550fd5028e840800720fa1b5430580bd1c56023482e88e50c7616d42d985af0ff621b43fb88ef0ff205246e880a30fc109ae105900a81471aac26984d70d4e09cc135846b0b361e94051892881df067482780bd1c563754000802f000600d401b80331eda40bc76d90650f6a1ffc75d9081017a38ac7f0827501de3ae43fd808c8fff1814052807b227a05443f5c7ff05651ed605e81331c55067605e8e2b00c24204003907d0c160674028902f0bc63d14003907d2102129e36b8fe0833b419405e8e2b00c24204003907d0c161b540758133092e17742f1888f205e21b40bec4d308ee0ffa075c60b21ed001e05e8e2b1fc204c4003904f01d64204003904f1fc205f473d8fa082fb4204003904f0c2a02f4715820f0fd63db20a5c0552229001e0038fe1210202f471590650db2052c000805d00be3bc47d0874f20e210f404687f90f6a4424897902f1e0a419405e8e2b0e9e41c421e81cf00f60f7c7708ec91cde3b6c052922082973f84840800720ca1b6403d8623017a38ac0ce8edb006602143fb87fb215648bc428828b1f423d4420c84a7087a10cc27c9071205e1d3c2fb8ef1029605f417c9243223e014402b82671cde3db412082b09ea342047f080bd1c56067476d8033010a1fdc855828b1f421fe489790650db21ed48178ec91e0b083c7b64ec98be23cac722c21320151ed63fd886d20ca112426984770f69067683280bd1c5608e40ce802f006a00dc7b6902f0bf20cb62249242847302f4715843d08663c14838419d9fc2420400390650db201ec1ef80bd1c5602243fc87f70ff64424855885110da0a2c7d081cf047239bc052804d033a00b40a68ef0847308e402980551eda3b84817423989a611dc23f902f0bee08e20cec17721023f841458fa1039e001c83286d900f6188c1ef80a5009a067488f802d041e05441618213065a0c9c1ac836304be134c23b80e4865b37540cf82b3895615b2145c617214d06760268fe12102001c83286d91baa099c15882b3047a0ef472283c1201606741458ec8833b067402680a500f60f7c871802d029e059c1b68287065a0d0a722c1011cd5001e75d80bd1c563f8408d9081000e000c01b8033205e3b6c19c90711c8a1fdc0468ee5887a4192722c0bd1c56046c13a805b1c89349e1698ee4800f3f848408275017a38ac08d805b1e8e1fdc69380069e8f02f40428e2a9deb17c48c44ee58bde0772770c5f11ea93b6630a8811806204a4482416590220592764cfa10c2e07e2745c13301112c6e30b805f023a09f404485119c6e07e211cc449065503ae05e8e2b084e419205ec2390a222c6c8278075008a02f4805844f013e419410e907d1fc23cb41088fa10c223bd409d8ebb1e9642ac46f863b086240bc89b9083106e3ae441a912f00ca09bc10b8f6d022203ac77080031de2077428b82d71d863b6a58dc0bd20162c6c3078e8a963702f48058e8b1fc23bd458d807300de3e8475d8f4b2156237c7644b1b8a22011405e900b1fc22c6c04f821102763e848328ebb084a3b6258dcef504723f8420c845520ca40bc7438b1b1dca237a764d0651d0f1b84212863a8a2339bc05e900b1fc2085c10e82111eda41f47d085e50482184479f8827105644bc855885111c23d2c75d90650dc204bc31d82b1084a3b2205ec2391fc202f422c90650a223d1c737812f0436)) (q (ReplayFast.packedGroup 6 0x11dc072819f219a15b40a8802c838305240b18003017a38ac20c81c107ba1124229904f20e20cb43fc87f7225e46142688497080a3e842d684fd039e01e410782131de23f847b6900b1e7e00d40ee8e6f05a2029402890a31db50cb68328419017a38ac7f0827b826a0232139c077029a44f211cc61d03f107067f080bd1c5640bc01b81630c8a10640a48003000e12bc2569065209e04d404489050ff216b430e9109225e46247d0847708fe083c1098e6f1eda402c052917f03ba349c795823d0592420c76d8725009a096c0cf80e48293001c00180bd029238aa0b1c003000e02f47158163029301840a441638006001c0a480bd1c5607040178037205e00cc76d80311cde058c7b6860504720b8c13987e08473058c7b68003017a37541138079047109ce0f680db02dd08e605283dd039a00b40a892150fc1070605e8e2b20fa10b430787e70381082603c88f0838302f40458e2a82c702f4715907d0382413c216860f006a058a0e0c003095e001a0bec28310960d5a0b1c16320c905e626285b082c704cc4824149895e413a08cc209233502e6472863a814313b42f6403989f20be48634003814202f47158ebb00b6000c81780370c9602243fb90ab00723e8413980b9014202f47158ebb00b6000c81780370c9602243fc912f221205e401c8fa10b5a18448c4907d08ee08647b6917f047a3f8479f8e6f009a058c011814501c102e60da81b1014202f47158003205e00dc32580391f4202e48ea904e817302f4715900b076604640bc814d01423aec02d8003205e00dc32580890ff6208c03f818f0a2e41c405c8335038d04660bc814d014202f47158ebb00b6000c81780370c9602243fb90ab00723e8440a8b81209e01fc206818e81db174439240b98b3a4192050c0bd1c56000c817843320c9000e0bc80391f4202f47158ebb00b637446e980a1017241c419c907d00063db401a80ed02320522076c5e5006a184402d87f90fee44bc85588c903ba23647a691bf056e0de413b827b10d620fc126400380723e840bc8055017241c419c907d0c2202f47158ebb00b618143539243209e106483284d1023a223c4828eb9000603b205cc1791d7602f471580b920fa419408e8239102205f405c907c82fb1fdc8c2817900aa00e47d085f720ca08e4268832d209d02e60508e6f02f201543b2875f2016420c30087df07fe1264249825a814305f483e817900aa070488a90830bc202f47158ebb02260284018805b24860fe430284771eda02e43fc81498292022205cc0bd1c5600c4402912f017207740cb82c902dd070620c80391f4202f47158ebb02fa41f430884a70fee42ac46b8fe082fb3aec05e8e2b022600c40bc80391f420ce4838817d209e1874215890482fb05e42fb8055065905e601c8fa1017a38ac75d805b000e375476d80330382402c0be8111010a1fe40bc91091de21aac2d6861d0c22413c83e807f0e9e41c4381902f0bee112479784a90a3a15b40a0805109320caa381c033086e3cd2355cebb017a38ac02d80391f423b6c019870282fb3b6c05e8e2b00723e840198ebb00b6419408e80850fee42ac1398ebb017a38ac02d80391f423b6c01981c12016419408e808502f23bc43fc91090b5a1874308904f20fa1d3c838843d0d5605f20bcc7f7245e0bf40bc46ab8d5641f405e8e2b1db600cc01c8fa11d76016c832811d010a1fdc8c284d1209e112456546ab817a38ac76d803300723e840e0900b1d76016c832811d010a1fdc8c287f9225e10fc7bc84d11eda413c30280570d551c0e832811d010a1fdc8558273930e3f820e0cedb038241f41398fe08c97046475d45b1801a4622139c0391f4202f471580331d76016c08d881f1e95070605e8e2b00663aec02d81c1010a046c7f041c180723e8405e8e2b04323db40198ebb00b61fe43fb910921563f8408d8987038216b430e9083209e17d42d890711dca09ca2d8c007089a3cc2139c0bd1c5600cc0038f35205e11247984119817a0464715417d9e6a40ba01cc17d20fa00e472241c18bde0b5c0428e6703b900e60be907d007202f47158ebb1fc2046c003862b00b616c47b680351e8e1fec411827305920b4476d81c102dd058e2f881628b6305f4107907c8383065c1e081c088f31c0c1634273817a38ac01a811b00b602143fc912f1a4e420c2fa87f7230a07742d685f1205e192405e8e2b00b6112420c85b082fb192c8278273017a38ac75d805b1fc2046c0be902f006e022483286e10bc61fe4884918908f247242bc87fb10da00e46e88dd309ae14ec3ff8145161a103458c47ff8b26137445f417d800e192c827808104e600e405e8e2b1d763f8408d805b1baa3cb40be9071088e247c58684a902ca050424c870180a20fe20bec273017a38ac38080891e5a1fec43687f9225e1d943af900b2106082c7b687eb1cde4194028860102f91c0605e8e2b005e00d47b6820b0c0a402c355cef90d4f111c921464b817a38ac216860f1d76016c7f0811b0fce204201cc0bd1c563aec7f0811b00b61b3c35386ab0072413c05e8e2b00b609ac7b6860f085a1f8423b864b20c900e635580391cde014438087ff20e2111c1fc47ff8e021aac01c8e6f00a21d7c7ef90828e0300e473782730d560f7423b8493093241943ff83f3088e1c048384811817a02347154701800e) (q (ReplayFast.packedGroup 6 0x1ee4805834c9ec7062c7b152718b0a168a181d0990f4e1e8c2ad830310d549be1509192a4db1f24887526b81fe06d2864c52f219137461d086a505423742934c3bb0f39499e35e81daa4cb0d9c1ad8e74a4c70ddc408526186c60d643448262a4bf01e4835525d80aa3cc292dc58d0351496634883d2869b0eec0db41ed809e09640f6430f8bf647fa186c30f069a0c32407c80f036511e60a784789e9b017c7a6525780aa0ffa92ac071227d0b5616a91c71df9494628a874aa33f17ec8cf524f85921c8a1f6c06d01d507e61f681f8a1fb17c487e4f1f8be2010c78f524b81a61a4a694c06d1a5143f602190fc9e3f028416b8f1ea493010c2f8917ea48b1a2406f44e38042138a87ed18921fa45fa694c61d1a51490634980d90d2948fe5628161157d48f62fe805109360ffa91dc6e104d548e62f19188a46f19443d486ed0d9948d6444923390020232918c419011103be2f782d701dd42b6856917ea45f108424b522d8be2010c7e1cfc322fd488e02f8088a443185c36a82dd88620b7290fc5df0c7548762c183830f0921ee24a887aa4331fac909c84f05613b662138ed8a41f1b4c475c27111d60a2a0b1c0430be2058c87e9188a4130f7c259520787be12c2583c6d909a52b9e12e8698920b24145798ae7053a2c1a579c29905422bba482cae315ee0a9c57946158c2a241214bc053052d09ae030826aa40b01b437d5203895e0502900c061081147fe3288ee8952b018404544fb89f62a528fec2f9102947ee2e4869aa3f31fa42de408580ba02122d7c0610dba177c216860f0b5d47d68c48aff0111213e897884ea3e7017c14551f180ba488a8f6c3df09711f7620c87dca3d702741114f259e4a23228f4c6770d02176a32ac77b0caa15b28f3c1d1039e0a3a8f2d0f9009a452a8f1c1bd157d47760c181890059476e2ca8771032215dc40151d78a9a14a214bc2eb052d474e1ee83e1093d474633f86750bb5473638d871d0bb547161d9818b0365321e2c98595190d470e1d98187035d46f6236849f236f18040a59243049f035c0d5424b849e0d2412551a5875a0eec3eb51a3a03a38642109034a32f03ec20a84b6a2f705942594e379c6e46fa8bbc3970f313e062c78f80a2db21dc1e1514b8b1e452a8b4c373053245a288bc5fb222e1a5214bc60303d90a4e14b83630525154e2b98e2b0aa545a6116824ca2cf1a1424f51638f82456635f9158a2bf1cac1924c45866e0cd462247e78f4a1f9c742c3371d09457639a8506a2b30ee43cd5153917a426c402515181a243e28a7c5870f7a16a28a5c397034d452639b8c58a27b02bc0ad8e62a26b03440d251338f9a16aa87bc58721ed44b62ba887e9cdf1c547374843845a0a6c4215121882a2c5a889c5870b51444638984dd1ecb3d9448a50ff875e1efc1e650fb88ea02b2076c5fb01da1a5a87bc7cb221543a62e591c2a1b715fc3c2507f8ee21cdc15b907f0f49431e38284e4a18b14ec5d150b5853a399a858c5870f9616a2853c3850799428e8c783faa10f1da43f387a4a1071f142d45065815e4192840c5890b5141f62c2817aa0e3122c2ac859ea0cb056c0d1504f8d4a1e8a817c917092a3e7a805c265096d3fee2b8853b0b3d3f8606891009f4314ec2794f9f845a0a741264f998cda15fc3c34f81872e442a7bcc57f0aa53db6236849e9ed70f0c1a682da9ed314c438987689ecf05dc283c4dd0a62141a047c5fb011d3d9645a84f28fcb1f9442b4f618e4641e233cc6830cf2176a7afc3a11dcf165c7734f5d8e6a3d6e1d087a49eaf04041474f5589fa141a58ccdd10dca156458c88f89ea70ea47a8c33f07913d1e35288f29c8b1654353491d89ba14c439a84f3123a1e92065c3951c89030606580c09e8b077c1764f3f8d4a1e9a060c0c100593cd60ef821e9e6317f49214f2da1ae1e0a795c20106453c1615b8ef98e323b72254c4a909093bc615b8edd86fa3b72722c5871c893b961c98ee4917342643d3481d903a22e2722c7c71c893b9e39a87a49dcb162424c4ee1921e21fa76ec2db10b63b6e48a87829d9342743bf4ebb83be3ae43c4825e9d73077c17747df870e1f7a745c0cf21f13a1638b87689d07033c0d14e7583be097a737c7171929399e3528dd09caf131447948f18b1223c2722c687221538ae48c8df79136167a6f7c6a70e26248484d918a9bdb1a2406982629bab15ec43f4dd385ce1c8a6e8c8fb0f4d2c66437848a91e31f342d448ef89d609222d8c3b70b61236612d87249153248484d887e904702bc0cd481f875e1f141e748118af61c4c3c148058e260fea3ffc7690fcf1fb449147df87560f3a381c58921651aae39d87a48d4f0e9439b87a48c970adc43545ed82c2066a2d8c0fd036913f64608926895321cc48c44a78fda1db224cc0cf03510d5e2c490fe865b16240d441c183820cb4036806b1bd90cb60e08df700d237ba0e0c05d00be018477341638be23cfa0a4c4511f3102f602d916c800f01dc85140038382058c05e8e2b000600bc01a80371eda40bc2fc924280070cb40038003095e413c05e8e2b20ca109c0a48e8a865b001c00181c1095e413c05e8e2b20ca109c256814902c637543fc87f7221244bc8c284d1092e3e842d681cf00f2083c1098fe11eda402c79f80351a4e45fc0ee8e6f210608f416880a51db6013488a902f2312) (ReplayFast.packedGroup 6 0xadc86c890f272b1dc439b92d2a7270cdc5cc539192423b9a9c7c6ff0e914b7e1da92dea71b188c2ed53458b161a142369344a7171eec9335389a1323cfa645c0e91ec5310e1cf83a7191530a699c8c29074a310a32bc2890cad21c61d2873b209a1aaa142c87112361e02140c285069e0a029c3d0d9270b439c7734ef98b06058477c53838bea1c82654c5831db931be012801701bd31a66548c6918dd32a639b873919514bce9bd92f301c14e0639b87fea6ff17940ee537d86e60932029c2f100a60bba9bdc01b00220382807c74b201d4de6013801901b90bce38f82f2a6ef2ef429e8ba6a6eb4abc5cc4ca58cda32929b9c10f08da1b2c25a537181c206aa98ec10f26394a1e9438c09055232229b7c669268d4db62fd8694a6d718bc3a653698b921a520c3c1870d594a563bc9294a6cf162c34287aaa593163c7c092c90ca2076a945d28b013d093e2c6838f049d146e94287770a354d9623686bd09694d8e32386f6a1df1bfc877871ea6c313f4281535f89c215b2963c38f02d24b1a96ad0cd25a94a761c7858d115a004c94e922e951343342c68a88a6bb439c971535b8ada14747605359921e20429abc2ed0c060bc2179c38f02d20bcc02781a2a6a31a949a88ea11fcd4d5603f818ea6a71574277533588da12d43599334a6a319a43528fe321ea3f9a9a3c381049a1e1e27587869e570ecc795527d857a49f294dd29b268e30c29a7c15b22954d361c08810a69702d4336824aa69308841148073223d11c6238836c8fcb162c3f25347853e0a6c60447e58d0a1e4a181c3a710920c0a0f9c1f303e21f92969c3a321322174969886aa6670ebc99953458f56127c735c0511cd54d0e23e8ef4a6830e9c99fc6a505054cf631c86e8a12b0eb484a533b8c5a1d2299cc3a3074e31ba99bc62f0e914cd625a86b90bb647a4300849ea6671f0c96242fb8c3e0bea944d28903654cc64838878a65f08cc12f4b19898a0a8c1d386a516314c8e3619322a65b163c8a582e70f254b263ba926903b6189c964532b8d4a3f92994c3a3209d4c9e00c802b02d94c9631586cca6471b1c8e65321871a1c743468796a63f0314056531d8d820a4a98dc47b09dd4c668d081b0a62f103c25b531584421bc41e852a18cf24a842ed4c698e6a31a2989c41f1c214c462578528a61f0af4191530d84e21e8a945c07125154c2e262848aa48b491412e4809901206ca984c38d02d203540d15307921e42643555191a3220fea982d1a1035d4c0e8d4877e85f718843dc427785f609da980c40d09614bfe34f90990f454bf63108748a5f713942b652e3874e3b9a783c6a50cce131447986e5069223dc0da884925c509de1d182ff04ee3c1a0f5c38d03d605a417652f980e2063a97bc62721d21d2297ac86106194bce00a818e9c8f081c1484dff875a425a089ce471bfe044c74b52f184520884039906a90ab01cc42a4f2b830e3caa977c5971e7d446e1db911aa5db035412e52eb82ee06ca974c3b50e8a4b72973d09b24c62ef2953c3bb254d4b9615f814d05d94b8e0748282a5c30ddc3c152df8e8a1ee296ec6bd0f714b6e2ad87a4a2371b0488d52d986ea0dcc5ec52d786c20afc96ad1a10369413e39b904ea5a70d4c3d152d183be0982967c68904c14b36206845ca5970db41a686578cae02aa3c5c78b219a4732964d0cd02e94b1e0f282ec8d4308c43508282a58b1af43cd52c38d0a0f4a960c6c1021e48a2181c30304fd4afe334822d04914af63868eb88a3748a4236810b0a350d4e1a982790611041e0848106a57714642a3424f82d2093a95cc09b04494ade38f82eea56b1c7c17852b382ce05a401652b18e3e0bca957c33517114ab6301871e9a4b13b469252aba3ba06ca16fc38d06ce0b7c12e52a9815e45a2953c8dd254b01e40da4c41853e0aac62051ed87c247b2951c1b31f82063a385c2c10e15305e3348c16a54311cc32d529f857e00b2941c74325054a760b3802c88e311bc238823aa533069c94c81a8a5370a7c1528bf4a53301340704fcb8352069c0268fcaa52f077c111529585820db2949c5c30b7e1d32948c2c105e9481e1f09206a51f008c0c7528d8e0a176a945c06f06994a260bb830a815702ac11d528785560a9460d528587761ee2941c73f0bb54a0634f86e6a4ff03a40da527d87660db284ec667098a427486dc66721b549ee0f38228a4f31acc35c85daa45f0e3c0d346bb83be08a235ac6b50d76176a85ac3a7216905e62658178a43f106c32f42d58c3a0b521f6c42507d93e86308921e952b10ac54a4e878ae23e826f7c5951bdd03ae21280ea8d3b183c743401380261a721fbc60107ed3cfe1d38f3e9f3711b47cd50c98b264322579c29f15e5478e030922e9e9f06fc8f140858066021275cc38d1d710c460a98310930f14fc7a7477380ca261a327c7730c9d1aae1d286aaa46f16143d54ef580863bd287fc627246d08e60368238a1830e2c87f478d886e1e32050c04101413e661c08f9889330e4c24c40f38a3203ca465c06b119511e61bb90c083db17fc0f642e185c211e292bc60124ad43de1c590f6a2ef163c8bb491f8102247a33dc775072e1e4c345867b0ada137c2ed51b78352479407046ab8b2e1aaa1fbc3f70b1a46da93bc3b7021e06da28dc4b10ada18b428d84169f373e6c25052758f861eda939c3bb01fe)))) (q (q (ReplayFast.packedGroup 6 0x433495982eb2593074412f51bd8c6247a2143c28703d6166496492950722162c9a287e50d0a46f2964d2c907221f246f392caa593166494acdff0fa5379e2c790f9014a46da6f2c5f50bf20bba3dacde507f10a1e0f585990c8e0a1c0ef86f304521a1c1a087d28cef2e542978b96857f2f042978bc8850f191c143845f057e0d0411491e10fc10afe323828708be1bcc0f585990fa64bec6f392ca850f191c379859907be103c15f838506824bb411387b50cee47a49649295050e02aa964c3a9075603da3dac34104521f843da42bf8b3207ac32386f30956103415f87d325f61ed25f7c5770ae615c45f742bf83ca08a4111834125921f4c02a83910f1e1e2415f82f4950715cc2b88a829bcf37e40b4922e9bcb0e3c0b48051034512766f3849d025a04dc6f242c18b16127a15fc2bf05814bee33f868507fd0b061b482c125f54d5e2c6849e901f18bc89d880ea5db0734976432b8656005c2ed493b9276250c507829b13d924ee9ab893b053224da9abc2a5053e27929a8c0cd00594c3e2e385d50d3547ee2df91faa4e74a141dd8265036507ae35e81eb261e49ca99fc53f14db14ec536530f83d64c3c99ec09d02894c3e07f81eaa5db073c10f52e9a06641442168e16a5cb48ac25852db876a1cfc9d24bdb86ea0dcc1bb8bdaa51b14d494648e98eee0af447441eb83d61f0c965c5991e9e39a456452c98422151c23252b788b6087422e407980ee01e49874c818aea15cc640529f871e438c94f836c9f2f09d41378f969fab09f47ea45cb8b9616fc38f52b5839a074c95a525b81a2496a95ac5d90b8e4ada651c5750ae615c4651528f8a762e5225cc56709710bc617886ff10c54a3629d8bbaa50f0cd456348c1853e0a9459e4863a6ae4ad2179c5930a05006e00d928e83d71af4942872b1d5a1eec3e181eb05e606fc5638ad7159e498c389853b066a463a179c7c30f7607ac72c8105071e1ddc1dd93b3101206cc7c886bd250a1cac8718ead05e64c245bf8863065e261401681df25c9218e0bb9287068e218c1a2830a90c7218c4608177130a2e548ee90c9172d4a1e5ce8985172a20448ee8713122a2e5c3f693aa85e71eec3e18b4316b22e745648843172507ae1dd81b302ee396408288091f221af4942872b071e1ddc8718ead25d20af439f831903020db494382f3047607ac4c291a085e7174c2e082f30d594a1e0df8ad715a22b3c93191052191499625e933c90fb0e8443e8ee6a283175c2e28724985330a47cf4f07876649aa756c0ff1cb132a605b9346811f45dc0478f8098534e2441f4bd98d8a054c5694aad9e7e439c86d4a578e2a32a2362c3ad24d50c762808ede8513180c3904285867e0d04163415397b20eec0d98e59050a2a2465681db24d21ddc18e93af250e1b141448393211e438c1b68c2902a64c2493291a10b8a1a4a18ec31d050a32b45ec8a890eee076c34f8a57077620245e693751f620d0c1c790e3253a2ecc2628fd0863b2f641dd81b3050a32b49348777063a2ab49d7928704664502556c285195a2f645449269077606cc18e8181063239640ed869f0eee295c7d88ead071e4b1c87191a0955707849764a8987761ddc1cb90e32591295e5448aad15564b6c52b4ee186320d0a614c31d18513ab69c98b769bcf12746f3812b1bf90a16734828517b232261d793a898874334946856c862712bc22d42859cd22f641d7828507161ddc93481db218239640d983130cae0db48538c2982a6310a189c3131851310e38382c6850b39a45e78b4d179a19a41548bd9075e429c5bb871505090c4e3bb831306320db4144834c98531ddc189831925952f665e88c4318522f647348bcd22ee3e0487c82ab0bf619740578f9116c6322492c8bb3098a2c642a78dd099132f3435280af0cba0e845a683731f3e08b47f3883f0ca21b3442486970c524cfc0748b168bdb0dec2f64c4398522e622f6c57d0bd930a65ec838b1d59156e2ad8ee097b32f3c5e68c4317b20a8c7444bd997b239a49a8908f17663e44333857f098a2d8c61486a5272d310e5e68bd91cd24d448478bb307663e445b18c8918863c1a9a8cf9117b24a1c5a6935116c54ede1bb83311baa42fe85f9192a72f2c6472b86e5022a0d248524bd99f5e2f629cac7a30eb61b8a5ecc3ad17b22ddc853c341214d2f666568bcd179e4e541e8832f17b23a229cac33f07a12f661be8b89272e2f649ca8ca6a76b4e1443f53958ab6243a165c3ad03650a167f591171fc508fe1bc823f05a60b2c1424ca78cd2329a7bfc27d1efd0b6e1b882daa5b70ddc72b52d3a1321dc496d92d2a6930ddc3c2519988fa323a2adc37d21324e542ad86a6a1eb18b48cc4cad87123ab2653c7150f0132962df85ff26910a5e14b822491f723ec99447db872e3ab2167c8410fb60b3c1244c1da1ea19449cc4c17982e329c60e866b1959305e6528667182d32966528c1aa767438c2c688ad08da3f0496a5259872a49629d3c1e1274d4ec61ca836ca75f31046448c30a75b180439246a38d7a4a1231ac6a30c6a1b9a9d5c7390a621da29d4c387079d192e1d1864aa74f036412e47098e12138416353a5858a0c929d1c2b705b14e861db810f23cd4e5615b9394a73f0df486d47118e22485a9cec1cd039e0882644cc41054632229cdc1e101b209829ccc5bf0d994e5e1bd81911712) (q (ReplayFast.packedGroup 6 0xf46cf8cd704b23ffa680d3c906be0d941e483c116b120c61b5877906ca1ddc133829103ee189c17c85e70ea2360428c8d9b0da2466c68088311b454f76106821727aa021c9e4835f06ca0f241e08b91013a2b2409b8d4091cf083410b88e727b94f7e7a5806d19d54f769e493c700da4f663ad8da4a79335b40368d3a9b7f35040368d9691cf083410b93c927b60d941b4832511fa239c47e8dbf27b235ea6dfc8fd05fe1d946df53db86ca06d29e4c20d042e4f5404390ab27b64f247a58cf50eb6339a9edc36906ca083410b832527aa42ac9ee81f727b54f76106821727aa021c9ee8d4d04e212bc6ed53dd86d20d941068217064a23f49ec53db91fa350c2b28d410b4a16745c453d98eb61d646b84087a156021c69c48fd889e145c47e51fd8eb6359a043cd51010e343c3bb875b1ace1d946ac83ef0a3235548fe874aa7ab085c10d877527aa356c6a887611ac6180c3ad910d1acd1b566b086d51aad4f5e36a8d550c5235829eac8df042e083410d836506d24ef46b98d4527aa1cac17f83251ae60d7c1b283c907822dfa9eac21b041a085c46f93bd11024f546ce93d71a5235129ebc21b1b924f546ce820d1a8a1de43bb82711b8a476417c90ec8bcf1dec3bc81cd07ba18142ed43e98bce139c23e83e8a7ab086c10682170ef615ac2b281cd07be308c6c493d51b9243d41f785dd0bfe180c6db8dc31b8e139c1f4847d1b554f5610d820d042e0f7c6b9877b0ef20d941b481cd0e560c949df85db0c061d5c6e353d184de12bc67853bf9a8a0bfc1b583650c520a446e2827116ad308e1ef8d451ae61dec1b5856b0ef20d942b28369039a181422590f50bb63724192862905fe0a446e2827118454ef63bd856b0aca07349de83df27a2181487a93bea7a34f4469d8d6b0c223cec3708d6ea7a30f7c3bd856b0ef215940e693d121ea176c31493d50eb636429eace030eb6376a9e8c5ff0c064f3430887611a954f362dc93cb8ec2373a9ded3bd27964f3c9e6826727a234fc69e93d38bc61a746a053d19a52360479d86e11b2d4f369e793cd1ada35ac2f1869d1add4f3e30786111a7d4f363bd87770b724f3431386cd0d9e3cec6c590ff1b294f363ad8d911b4a178c34e8db2a7971dec3bc81cd07ba18142ed8627277d4f2669d93c78eb635329dfd3bf278b1d943ac8d7aa77f4efc6b88d7b226e4f0e3a98d78a77f1d849df93c18eb636fa9dfd1370eb6377a9ded3bd1ada368470187610eca36046d191371b354ef69de8d770ec237649df8d8d226e1d946dd53bf8bc61a746d753bd8c1e1b5c701863b0bc24ef473d8d3ca77b39ec69d8d4b0eca44dc6a153af9b3a36242108cc2a727178c2f08d8ea4130e2c90441f980da07e258fc24322fd2c4e032826f03f1213e42782b496232c4c58f866d16212c4e33586691625102e0358501081507e630881f8a6e316142d452fb86920a0a837c0370c1e41bc79d5019a5f640fc80c842f20913e56036827105163e5415752fba5f640b420d905aa5f7100421192fa902700c44095317806a022212bc61d04ad3fc67fa841d1fe14bee812841d207d4aae829906309ce407a950cbb5169e02dc59b5291875a4aaa904c7cb0f3147b68c792e088f714ec389857f0ede13742c98ffb119e2344459909b09de1e0c3bf834b08f621328f3c2a7078546f634287bb0f2945561c587c92585450e19883c2a2770cdc43e4f659baa1c647b2450b8e6a142a54ac0351529425601a80048cf7163c33d491d8b2e247283fc3a520fd3aee1c68eba8d5f01dc35746ad80ee1ab2484c06d12111f9e1d087e69fab0e946104f978a2e049a7bbc1eb0fa53ac61d0839f073a30aa747c3df039e46f273ac2ef02960bb2718cdeb1d1e3ac41388e969bd73e5c7ea8f769bd30e043c149d387c248220f2c1e50f1703fc0a2446593a61c4c4ef42f58ad612d2149c2bd10c5049e03f8416822f18c42ed41138226045c6f581271c610a1e2369356846f176c11b92a083cb0a1c72881e50b3207ac3e98687050e0e3473a81b4822f045c08d8de883cb079484a859903d60a1c3c584650dda12d42b391ed096e1f4c3c48293039e18c4040915523a20994385429383ca4e4c3c541e5850e39443c586ed0b3207ac23284b508ea158c25b86f10fa61e249658391245247b40f2911b05260edc8f383670416020495982f483cb44ec11182e303ca4dc2232c6ed096a11cc91491ed0de24c5c94884650dda450c25b52918bfa1a6c3c4839125f61f8400b8055252247429d2c3910f253d6e2ca8f5aa52b11d4259513b81ee3d8c48f478ba74a0a1c0f5859925da4a5437786c10d721acc113927b1bfe1f4c74d878b275e15840fd83df01023ba48aa913b0e154a569d292ed050e07ac2cc84b5096e1bcc2b1856b08e6188c94a93af87224eba9d2d3a5050e394496553af8f161e4a9d2c28703d616641c781b5265a0eb43e946bb804600540704287a75e0a1c37793a506821aea9d2c287274a1bbc35d93aea593073496453bb925e06fc4c253b98b1e1e4a9d7d3af050e1bbc9dd8f4927714eee9d782870dde07ac2cc87d307223a6c32b927d2773082411353af86824e9614386ed03d616643e98391265a4b2a9cbc56b09614e4e37882269ceb0d8c73a5389a566069a143cdff050e16640f587d30d0e3a6c082810b25960e342c7914b0f26) (ReplayFast.packedGroup 6 0x191c5388d4e98b73bec12b48e78ef21ddc69e861d18b636443a3874909f2146417c88e7102a471c9004c5b9a7a18741b283690e56483417f83251076224c3bb8a4100c21cd420484271b0928e662d8c6d0382021c0e68cc30bf2366c65e8a390bce36fc65d4a39996a18740368cb706d60d943bb83690c42187c1928ccb0522331c40382ff04e220ec51c88931e0536fe1f28d9b197a32d43bc87771b7e332c01c88e7229b14643a340398c3a01b43bc87770e8e00e43a44dbf997a32d417f91d9197a106c65f4d9b8ef61de41ef938c9a770f7c87a4d178eca1d846de4d158ec236c2688c6050ef21dd438f4d0f8ec23322680c7750ea6172c6bc4c6d98da35ac2f38c5b1ae618f467acc211af931b60438227010e32e46368d6d084234ec6a88cf50c3e340267acd511a7633d4680ce7b1aed33d667986ef1af933ce3bd87770d9a099c6944c6d8ef61de40e683df18b635cc2fc938c98b7021c31982269877239482e8c22985710642354c2388724532466d1850921102e20c843908d63602106c46b275d07061b483650646021c2b4822710ce2334304863d0c3e188c29581c11842378a0e0c1c106ca0da4191820d08160dac1b282910eee355469f8da105fe09c451c440b86d60d941488777081634346a483010a0228e463686a518d5102e3bb880705fe20ec449840b1a2a28e41388d0e9473309c39a8c2a841b0dac1b2829106d20c8c6a88d3b1a2235b46bb83050a02083247ecd9508423332466c1cd06d20d941918087044e17e4433877b0ef2179c2ed82270ad20f7c295836906ca0c8c46688fd184628e46658da50842364251cc77714720bfc1828d10984732d469f84211a7923361ef836906ca0c8c20c8647119a30846a7856907be14ac3bb8de305fe28e65208735147130861af83650eea1ddc538c3c90fa1233669d8d111ada23346bd48fd8ad20f7c295836906ca0c8c3bb8a3514e229fc39d8d7b1a9a0bf468b48e791ce33046cd84211b0d239e4738cbb08563602473c41d086e32f2433c7790eee4bf210bc2171b0e10c46d448319ae210a46b643e987d235b2268c4d11af61d846ef44d18eb64f0a1f4c7611b45085e21a843b1b0908361388c26810f021c050417f9afa1d6c6f14087810e106410b820d06ca0da403883e904ca0c940bf851711fa3cbc17a41f7a78a07da0bfc217010e10641f4826502fe07dc1f480870832085c13293c502fd0fa6043817f083211ac189c313084a10c46c043139b2e107c6c241f7a78235c20bfc087042e083410d87771ae635146ad81f71b3a01b430e817f06260be417f8dc907d2189c6e2828b1076224c781874a87d31de43bb85e709a21d42189cd730ef21dd43bb831307d243b46e48757255a371a1f4cd5b1a8a0dac1b282911b8a09c41f443139a8a367430e806d00920d941b483251062189c6e28d5b1ae610641af836507920f04189811122f120c63bc87770bce1d1c268cd890a3210746db43138eea1ddc13888690d9e1f446e5417f843608346a281f71b3a085c6b9836506d20c8c689817f05fa20e44338d5b1ae61de41af83650eea0f241e091f718b60b2438a82891b8d07de10d8d5b041a351410b831303ee35146b98d1305fa0da41b2832306d61344257829107d113466a28d731a260bf41b4836506460dac4184313843608346a282171ae6021c20c836b06ca0da41328dc9064a0bfc18984d110630a3c1f4cd5b1ae60d7c1b283e889a30c4c10d820d1a8a085c6b98087083209946e482ff06d20d941928d5b06d60d7c257829107d30f241e08c208627086c6ad820d1a8a07de1388312810f085c106821b06ca0da49ea90ab010e35cc6a28d5b07d2344c2688d9d03ee0fbc2278dc9064a4efc7cb44d1810e086c9ea820d21ca35120fbc08704364f5485582171ae608346a28d5b07d2344c3bc877703ee33c413780650ee607d4403860905f2239c6e441f78436083410b80871ab6308c1ef93d5215635cc6a2877b06d615ac1b28565039a12bc1488dc50c2e09c40fb84d105fe43d46e444d19b8a36246db8d5b0bfe180c6e18dc709ce1b4c3798c3a87d301a40bf82fd051636740fa8313a7a23712043c08701430d940d94087841a085c9ea8087277a238488483130c12184405093ce8627083410b93d5010e42ac3bc877706260fa47a591bf05f220c4268862d11cf14843a844d1a30a42ac14591bf05f2239c3bc877719e61d4431384d11b4133ce27c851908121d946cd48e78ef21ddc6bb86270ea213e429084091ad920c69ea90ab0516085c4188ce71aee12bc8728d6c90634f54855828b230a201c67a8ddb095e13446d243e9862608349ea918507d2125c69f43e9841a085c69d93d5010e4ef4470910907d24f1a050c20d07be01243bd8779039a179c2ed8d3d0c06079c6a580a11c5e33ea1f4c3df0ef615ac2b281cd0c5a0fbc87a85e71a8617fc3018d3d1a82351c1f48d4a8627086c106821727aa021c9de88e1221242ac3bd856b0ef215943bb81cd0002239c41883df0c5a0fbc290826521ea179c3a8809d0bfe180c0f182f90626350c69e919b1a950c4e7a581f704ce09c41898cef19d2466c679431386be0d9418986f31b5e0f2409b89049063239c000820d042e4f5404393bd11c2442485593dd00da4f7c4188d0104e2368431385e71b0248e46df84771d02))) (q (ReplayFast.packedGroup 6 0x11f48c4888511da21b433781e70c1a08346d18d791bbe046c3b285151b7908363898715189d079e6ad813509a5070609280570416083c043877b0ef207346618cb9197a0f7c31881c10bb50496092808700ae083c661820b19721de43ba81e70ec21c7c66441e780ae083c04381251986082c65c81c18c06343a092c40100ae083c0438125041a015c10781251ab61dec3bc81c107ba18147748dc503ce223c4368dab0fc204d40f6c477160d079e0e085e70c1215120e0c057041e049403084011b1200dc0e08057041e356c098863c838301843fb91850382372430c84968383018408d84f90809049602b81250bce18bc0e087610eb634446ef41c180ae04942f3862f041634046bd41258382015c105812503ce07b2144c519023507b6216806120de1b3c6108de083cf1de43ba92ac824b07046c78d53085a183c0308497112a224c40088e5011604942dc803319aa362c67f82eb03d9070602b820b03821d846b541c180ae082c216860f00c220a40e0411b8ef21ddc08d41c18c1e3cec3b086cf19e9046e317874680af07040f3811b1a72015c69e82891a7e4f4c08d81e7010e32d402b8d3d03820a2469f806118750a261448d4305c6352c17287531a990b963bc877705c90a261ef877b0ad615940e687591a9a43d4301828880af046c0e081e700ae34fc1ee81cd0c0a15943bd856b21ea353417187531a95015e043811b196a070469c805703cd0a263af8d4a80af35041718d4b0bc210b403085e700ae03ac34e81351a92237c4728627230a41746a688cb0112343401985b319f509ce3bc87772675046e13988df2156021c0e0811b196e079c1718cc90ea61d7c6658cc105120be418c8ea319610a263bc877724a243b465e8f39198d09ce04381c1023632dc0f386110ef615ac2b281cd04e632ec1ee860505120b8c66485e10ea618ec66590f5235e32fa144c6e1197d09ce04381c1023632dc0f3861104e633243af8cc10ef21ddc3a98ccb199a0a2420f8cbd05cb18b428a874685131de43ba87771e76380c3678cc70fa20cfc876427385c6070208dc1e70512046c216805f2079046e14490ab11be20ec82e88352212079c30881c10ef21dd4172811b04e6179c30283dd0ef615ac2b281cd0df617846d18dbd21ea1d646ef411b85c6046a172c2892156237c41d905d03ce18440e081cd05c611a41ee86050bce1bec02f85df0bc20b946b18da31b9e10fc4098447038a338237dc6fb087e18ec37093d68df71dec2b585651b2e36c487a91b088d3070417182892156237c41d905d106a44240f3811ba726046c21f84391b09046e308863b0236354c3708d848237184431d805f006e48e404484c51aae365c37d811b08d236ba144c05f03ce0a2421f842d0cbf355c7a5828b0c9f36bc6cb8469895e33b2172c5e11b610a260e087790eea09cc0e081e705120b9423488e520ba193c02f81c103ce0a2417288df05163d2c6c68ce9095e43946c0464f806e04c49114469a726017c1458611237e0be441b863b0dc236c43a9864f006e0f547a682a3054209a402f828b0c2246fc0e592230ff24174884923908d247ba327c7790eee36448768d8c88d31dd43bb87170e261c3c42b84690c9e24849948c8d0682315a172c61100be46fc17c87790eee0b8c6b187530ebe359c6ac874924a20b946aa42e38ef21dd4139428983ce07043bd856b0ef215943ba81cd07ba181414482e321ea359c3a982731ac50b8e2f3805f1aaa0b941718d6285cb17843a98d670c4e35840758d5685c718143bc877505ca1c9a144c05f03ce18440e0828b051236bc37081350cbe0b941718dd91a0a178401988698c762c3c911465f80be0a2c30283dd0c2246fc17c877b0ad615943bb81cd0cbe376c87a8da1011a1fdc8c2922504ad197e02f828b0ef21dd43a988688513079c2f3805f03821de43ba862711ce465440989d30cbe20dc3a98a35148207b41448ce094831de43ba82891b9d28d6302877b0eea0b940ef8dcf19c2126c34d465f83ce070402f865f11cd274e13d8db291cf179c31386290ef21dd46d2875304e6368a434c2891bb120de36e8fa084e70b9414442198c5236720f3c8e7038208640438cc31a8a017c6ad87790eee36ac09a81e7106e37142578d9d23b2475417c8037006200cc8768d8919b6340c6e480a5060a09cc68948378eea1ddc30b827105161b644348837077a21b426b85990fa6372a0f3c1c10432356c6a28dab0ef60dac2b5877906ca15943ba81cd051e33c417a84b313a609bc31485e70bb636242ff860303ce370c7b68dc708fa30e438a8c1e91cf070410c8087198630ac6c4863f886636aa0e0c1c1010e089a31ec0870112083620c820c838331b4043835f06ca0da40e0863d0c4218fc19288e718420f2c51a4a398e6a378a51acb81066a2e4247acc4518b20ccc62348e7839a17e46cd846b184223f46d341c1839a17e46cd8a3918da0704043877b0ef2179c2ed88e71b0200dc47a84331b2d23d63bc877711ea1d1c0c5874891eb34fc6d2920d1076417490d48e791ce00dc2108a7111ea0da41b283250eee2904679864714fe1cdc51a4cf39842353a520c2ff14821cd462d48f59ace353430e88f50c8e33cc73d8dda91eb192447a8de304e21bbc6ed4a7191ce10843bc835f06ca1dd43bb87470e9213e417c8c5b1316) (q (ReplayFast.packedGroup 6 0x1dd486645238a460f7c1ee845a909f199c95547918f222a2c3368a008f23199c33489f68a470a2c4c542af875646b2145c28b07be0abc427841d086a10bc81a42af8516148c1ef83dd146a1074217821b043a1e447f885f100860abc69381dd20760b248a042af8832148c1458865146a1074217821b0f220f7c7dd83dd042a3e242e685c510562144324901911d61b3c3789039206e09c412182ae946b0f7c51a83dd0a4608748088865051610642e685c50b3a268c4c28ea50c9128d61ef83dd20320f74145842314821bc480f86ef20421b3c2918fb510ca086c10a87911f0a090c7ca4865851628d42118865109e0f741ef8523043a3fc41e08fb4946b0f7443283df0a460a2c4278fb3043a0f047f748658516107421783df10ca0f047dd4865851610bc21a841d0a460f7c81a821d1fe9213e1ef83dd109e405421d9010909f10a4211901c8517148c1ef83dd163e2c3c10a8c2b05163e1c51a90190d9e2c3c37786f1109e21948144c47843a0f4251acb1f07ba2904587428b87ba2c7c58784190b9a17143248b1f08360a2c82983dd161e0f7c378901885172c7c29183dd161e085420d8f8f00da0874623821b0f2230ac20c85cd0bae311441390ab05162054403905505f2416451a86bd0e91311e7f9841b1ff131161219248987706644b74c3986c649aa58fc52307be0f748098b1f1f16085461c4b1f87be0f748098523163e3fdc10e8c38963f31141ef8c3b1f7a0cbc1ef8f3d03de088458f813720652c7e1ef83dd202617c402190490d9e1bbc3789045208609c41219213163d31161ef83dd202610642e685c5206610c4324904098770f7c1ee90130a46086c61cd041086240ca615cfc508363eda3c8c3df07ba1e440024c1f870e46ca587cb0f2036107c8284b0f884a106c813484fa0aa106c8154523909e2c3a1f1c3df07c6148a587c3df07ba2c3c7058e130836385a587c3df07ba2c3c213843320252c3e1ef83dd203610848194b07a7021a9a57fc4cd10d224d253fc5c50bae1c7a27dc3df07c6148c27d800294e316148e94a41883228d62e685c50c9123ae1ef83dd202210d481a852d203210642e28f28909f213c1ef83dd11d5274e21c931291d723ac70384231c1123ae217841d1c21213e21b884e91cf160c254921c9197027422e48858b424332434c3df07c203fc25948578eee4332427c3df07ba10f42159010906f10fc2f1803723122bfc40948298b7e172434b481380b6047421f80888df7017437d47e180c200d47e1470f8bca18ea37dc03501151a761c086690aea1e12337c5fb0f1239820b1c47f02c517be3798261182107662f782d30782213c0ec463f8bd62c7a31ec5e50d39186632893990d25181602191c88c07161c90445ff8c5a23522f3cd7d0eca372a2dbc17f1b9516ce02f8135241d151630881350dc221a2234c56b234d102e25781b487d33324171c7530ebe332c1728cc0851319741b5835f04c633542408245183109ee3a9875f1b660b946d4406780ce12420cac6ef272d064e3bc87770c5e0c5c3a4400f8326065400742599b961d4c6f0420f8eaa358a106d18523c5082e4b08667129907a673492cb15a504968d78cbf085a365a05ccd9d1b12106c6d540878dae01944754057810e015c10780b9024a18c42f381e9041618fc661420b887210c465f41e99976362421f8d84824b02e40928057041e021c65e840b1b39079e1f48e02817302e40928d9700ae083c10580b9039a045c3018dab1a2a35ba0e0cd171af21d7c6b840b9824a015c105820f039a02e430181171ada36740e08d810bce18bc9ec41c1839a015c05c8603022e04940f38d9f041e36746aa81c1026a1dec3ba81e908ee11fc34d825919ad07a62f18037246a46220f3c057041e04940e680b90c06045c6ce8d550dc2021c3bd856b0ef2159432e81e7093e117c6c0847d14d6323c77486f283cf070402b8125039a02e430181171aaa04d41078d9d0bce18241f485b88173070402b820b041e021c0e681e7041a11a431881170bce17740f181e901720a2436d863b11c22394884905d05c609ec6a942899ab636246898135006e11f402e91f48173045c2ee80810a8a16cc14480b91ae635ac6bc8cfd0db6349205cc5b7026a1b7c2ff84d3011a11f482e80b91b1117fe91988ae8b6f47f46ad45b3810215142b5865d0aca127c32e835f06ca15943ba83c90b4a069c74d86f9182e1e2c965454587be05340168365020a06d2234c20d0cba079c0e0812500ae082c1078d6d1b3a11a46aa42e3806e3a02106c20d03ce070402b820b05c617fc6ba8d5f08d34f3409a83e991ca0bae82e808c85c708340928057041607341f481178ef61de41ef8116841b049402b820f0ef61de40e68d9d1b860f7c31882e283cf070409280570416083c043877b0ef2073430485e703ce08346ce8dc307be0b8e2ff85da841b015c107820b024a070430485e7010e07340f3820d0ef61de430582e30bfe176c1ef845f1b4229dc3768da685c74f2c6ba420d824a1dec2b58565039a0834370860d1aaa359c6af83df0bfe43d2106c12500ae083c3bc8d5b1b3a370c36c83df0bfe47fc6e241e783ce1b7c36d8d5a83cf15ac2b2865d093e18243bd8779041a11f40f3927b0bb60f7c22f8a6a841b35ac6c487611b1d079e2b585650cba127c2d685b7006e) (ReplayFast.packedGroup 6 0x1f342e985c51f5e1a6a156c20b0042268c14587cd22250a2e4c28869125e06e44b7402b8e260cd4583402190d24eec15683df0b2a0b1c1058d150d3e173401580210bae0eb42638a8303660a2c4a4833f0e92063c1f1852d0b3e233c84c87a7074e0e9450644c78d82082a1f0c3ad24d90ab6434869f07be1654156820b058e2534360893d074e1e9c490909b0ae60f844a283ad24da25847bc8939070e0f2443f8341127d0f860de8935161e25849318952855b0b1c26182ad037e2922156c4c3058e0f7c10586c1142e1a7c2ca83a70f4e248484d83e1055a343c54783ad129221fc1a08a2687c3130c16381bb139d0f7e1058d1513690b1e163847704161b3c1ef83e107ba0a2c69f93570dda131a145c28b12dd13ee12181d8898f409481f906114ee178c3078f3b1e86237c00088cc85bf178c0218f42858f082c1f083dd0a460b1c24f935710d2082c68a82df12ce06ec4f142df925e15bc16f859504161a7c1ef81bb08ca1b040fd89bf01d20e9c3d38921124a04dc84d884b25f61e0a16fcd1713bd0b1e434820b0a461974344828b058e1bb465684c705be25840df8a6285bf15d416f8784898f0f741f0820b0a461974344828b058e163425080af0dda32b468a890f122e426424a84c71416299c8b492c11441131e105869f0b2a1e9c1d083a70d82284216fc377070227ba163c20b1a2a1a7c4f189df137216542ba83810d821e144df890f074e22e2145c1bb10d224ba142c7bf221d082e1058a6f050a453c1458a71077649ac4d4892f098a2642145c5d30b8a1a4c2c28856850b082c537828b058e0a1442b83bb03661e3c442428593460f841ee82c105090b1e53789a304161ddc1638d0d05090b1e2638a6f05be1f6410582c709f61b1442744fb8eee1642163c9a3050a268c1ee882d058d131e4d182df0fb2082c2e985c50d2a1a4c4e586c5132d0b7e5458a6e850b3ab4263420b94de0eec42b828509f6082c1458019004e29fc475926b10ca161406f932705be397461d8ed2850b0a14537828b10ae16844d189db0d96271c7568dde8d9706f40df8d2489f729bc10588570ba6171427d8696850b1b141458a6f050a1b2c1058791075e43049348c8d03651e469bc82c713460064015816d0ba6171434a85d710ae161416f8e5d0e3e3b4c831819908c91b2e362820b14de1efc3bb82850f8a213c2c8c59121990b7e3c88ab7140e19ac54742c7946a25ba142ca6f004e174c1058777075e0e24142836d0d9608ea142ca6f075e00ac2eb82851291082e01085cd14de1b2c145820b11d61ddc86685c51b7e0ebc68685d3161e1a4c0d98df9223e175c38f82df248e0e4c0158cb91bfe0b1c1b68251000a382c51589ae9c170f7c1ee90631f9a40ec8118f93188b43944138c449bf3062c2a342df805600640cf817106820b7c75c4dbf94de082c47589db15170a2c53fc3bb0366221695d9268841729fc105481f850a0db2105c9a914de0a2c6df881f12de1ddc2e985c51516221442b85850d2626140dc820b20cd377e0dd81bd128936fe4b78a351345207e1c3881e9517161c42b4a7f9d5a29ba53dc05704bd29de1ef83dd204a40fc20f906094df174c2e6895a94d7426c3bf4a4180ae0dac1af825e93b72c3c3ec49cb87c20f742c680db09410a2e2e685d30516256e7c886cc909f174c2e283e107ba4de425084a309f7162c34a44c79482256c2618a8a8517131c27d89a30eee17142eb8857109e34342c5871f10d20a2c4cbca3513b50a2e14583df005600641ee845d08b6265c0b6821b20ae406c7688f1f0009213e26383bb09f6268c1ef83dd08ba116c10e809d109e4eec4a4c3890791213e42b84fb13464b2c8608590898f13ec4d1828b1396131c4a4828b14d629dc2e985c507ba2c3c53f8a7b0d26213c53749cb851613ec4d187771a1a25264e581bb1d5a25224cbc4fb132e268a520c4c114812bfe1bb90da898f21a4263895b099229da263c4cd098e25224edcaff13b535262168e089a7f0f841ee86eb26ad32e620c8cb89a2b345475681bf125d349675689349a2f06ec4b049978a76265a68ac6bd24ea2612688c6851f01343e2ba8573151d34362c690cc9a031c4c8c842ad8f9245dc2e285d7055a452a67fc3891ea10ab615683d09963496c7458cb099fb033c0a14cfb8afa33d638b90ca9997163c1cb8f812586332a679c3950d0e1e5a291c58b0a45332e34391b6997315341454cb18d2e3e020d5c3970355323601580210632482a636c58d2269316686d8667122e22642444c578e2630aa627c7d702a530ae1bb8f2c963f0df486b8dd4961f1dd42c790cc94bb0d840d94a2b8e2628aa520c4cd129928ae38a8a2a94731d1c51c4a35837624ba4fbc8d10b3d232e8ad859e8a470f841ee916689f7169427d852307be16ac3778df889f7148c2e685c50c9200642d28585004e232c2c480df0ba617142c386930b5615bc90383df07ba117429185cd0bae3e44366871f0f8a1ea410d8261146a1e4427d89f711f2426c90e84650efd27de2d592070b9a174c36687c50d3e232c291863313ee256c48286e293ef481c34f85230c6627dc09b86e2946b258453181b913bd232e29185cd0b8a0f7c1ee88cb0c9128062c387bd0b4527de47589db037229744c5c7c50b5523ae2c4885689f70f7c1ee903720a64aac27d48658b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200411c9222807300e46e082730102064c6a7817f1b4e080c6ee80391b8210a402b8d370bca0962101c17f1b4e00e46e087790eee15a41018d4f120200e41398dc0840709cc214893c807305fc6d382d50102080c0c98d4f00ae34dc2f2817f1b4e00e43138ddd04b348146b4420382fe369c1018ccd085a015c69b80351bc6183c2f2863307ae07243ba877705fa353c12c832305f20c0440a8c5b1bae20d435487350e5e44bc2de8ca10cca2322191c17f1b4e10b402b8d37006a183c2f2877706460cac39c83272402461c8bf432b98b61cd46334327847a18cc12c842d00ae34dc01a860f0bca0f5c0e487750e721cc4900888d112644bc90b88e503ba199438782c91bae1b3c88b43238eea1ddc650873718c90c8660a873718090c063bc877522e50bf60bf8da71ad20064216860f00ae34dc319877905fa1c3c12c86d70dba37741878dd685fb10b402b8d3700c200d4472905d011208e609a8db48407378c0bf8da70c1e35a417e82391b2a080c6da42398c6608e217ec17f1b4e18cc20f82391b290b562128db4847344dc12c4215a4d6027a0bfc365036605fc8ef8dc08407015c69b83650dc2058c6718ef7036905fe10a8d9502fe378c04087591b96080c21b821d1999080e00c817f1bc61d646e586230a5a1dec3bc85650472176c2d18202847317d43aa8de0842b05fc10a8623047109ce3ac8de2847308e46f1421582fe378c10a82398eb2372a10ac0190a5a02043bd87790bee176c1959271040608746da843d1999080e5368a7282ff09940504081810235f40bf88671bc61d5c4a68de082ff35f43ba87771b961d840bf90ef1bc1020610182391b4e247c0408dcb0bce05fc28a8dc08103080c0e782391b4e045c31880811afa015c69b8215199a00d41b283690bea17dc6f08d951a4e20bc898878d1b822b747cb83268473006410181cf042a35f402b8d370ef60dac3bc835f06d208e46e586250bb617d42fb85f31bca378447e8dd71ad2097c169824317f508e66be80571a6e08546668035085a179411c8d190df61fe489785b903b908e6101832102fd080e17c8d7d00ae34dc10a8ccd006a0d943bb83691a9e0c9419182651b4e205441a883b225e41746938a951bc237042dc851903ba2b7c2f28dca810335f402b8d37042a333401a83650eee0da404082f9040608e46a78323031a01fc6d38815106a44bc6938de115be16e49bf8dca84730804040420386ca0da4192807d064d02066be8215199a1dec3bc85690472020403e8da71a3209cc6f1852b0602140462f820311fa10b427185f71b9509ce3bc8777266d08e616a8de3047209cc6d342399a9e35f410a8ccd0c3a08e441d8efd1a3201dc67b88d71ad108e66a7861d05aa378c6be80571a6e085466680350ef21ddc82e8a951b820bf46f08d27104e42ac11c8efd1a3201dc28c8cf70ea209f43138ddc85fb1dd43bb90ee85ab353c02c8d7d00ae34dc10a8ccd006a0bfc4038835225e349c6f082d500fe369c17e91d885ab35f402b8d37042a333401a8d4f00b2201c41a912f1a4e378441d905d1a321bec17e82d51b4d0bf685788fc85ab0d9403d81b6842b35f41b5836506d215a46b4821500de01cc03a807119ee0a3c6a78da71a320c8c13782fd12ce378c2958501184d085616a83cb128a08543bc83650eee0da419283230c4245324a6c7790eea25324a2c3cb0ef21dd44a2894d8bea1c7a4a2c8671bc635f43ab8de0879735f41e585b980ae34dc3ba82c905a616de3918de08797372c16a85b707de369c30780571a6e17946b48775079644dc6ca8043083e0774417912f226223848c4863b0b7211dc367919f1bad0f2e6e58d7d0ec2378216ac2d51a9e08542f38dc085ab37046be83cb1a3225346d3894505a925361b2836903de0c8c13981ef00ae15a4293891104410f2e6e08d7d079609944a943cb9afa35a46e081ef06be0d941e5836b1b4e25844a68ddd052209c44a283c11859259e02b87790eee4bf497849619b8235f44a9c75d1bc525363138039128b108c6da493f808e45e249ec627007124e60a88fc106b2069a49ac58921a247040d9492f803247948ee491d869a148425b451b8d7a146a475c4a524ba449a131c01904c6097c052912486bb0d9c1ae82ec919b090490c48b98eea1ddc3e840c38032030c9a84885803203247554869a47a4eb43c948658e6a1f9a42bc8b51141213e389857b123920b62b285a88f6f1c4c48e479185460e9c73346cb8676451a2ebc5951e7d174e74f8f7f1fcd17361d590f28b8b3a747be827d1fc91646067825c8a47232c72244c78f7e1eda232c57507c721fc29a8e2a87bf442477a43dd8cd642d2163c0571a5634842738d328517015c00282431aad082e1b58a7a803300649034027884a10fc7034021a1ce3de200cc02113460a2c2c490cd0b5200844d1828b0b120d7c0d4886900ae0dac1058019004e1bb412f8a7101c10ab61d981b2851700844d1828b0b0a082c53886ed0b510a2e4c8820b0042268c14587cd1f5e0b1c156828b0ba6171400c802701ca1a6c1ee820b0042268c3e685c50bae0f4437c821d0e3e12744b0893912a602dc33687131cd90f76105802113461f340a383d1043a1be2163c2c7055a082c01089a305161f342e285d707ba1c7c2329085206211f483642c7855a082c01089a30516) (ReplayFast.packedGroup 6 0x1a4c85582670bf63d340fccdb1032b1d4c16a408983f2015c1b5856b06be15943ba8238810f080c01c805706d615ac1af85650eea021c04481950dda07e411cc4a115cd07e60f3836b06ca07e412c8219808a3c9a0fcc7750eee086460e41e780ea11a20cac431032a079c0fc4195832a182c370805705ba333c0f3c04506ca3d040da41958c1610c4370877b0eea058c16f870f08ee23848979249047a1a6c2fd81951dee0bd20cac5e300860652044c0390406021c21885e30dc2015c3bd836b0ad60d7c2b287750112128412e869b0d3217ec37681e7006e07e43058e0305ba23846678195832a33820fcc0571a62058c66f41e783ce331a044c01900720204101808708621b843bd856b0ef21ddc107808903ce331c376830f264a332414682e30965079e02b8cb30086178c3bd87750c16380c16f88e108ee442489786052492077411e869b0bf61c5c6644089807202041018087041e073c21885e30dc2015c2b585650ad200dc09a81e703f21bb46988e030c2a23844728f5922124174318811723de02242fd82c700ba3e5c68541f988620d949358b0c83cf04d401c8081041e10c4370877b0eee079c58681f9264a0a340a241f98ad607e20f3c6e1026a09ac21886ed03ce00640e7856b06ca368408b84b50bf602946ec8f1f1a0a013400381b2841f015c11141f981fe12d2043c6e100ae34842f28087048233540fc8d3d041e32ec21f80350a89083e69e80571a421794022820f16263d04674420f808a34f41898075013e044409d8ce91e020ef445c86ed05e907e60fc8211197507e602b8d210dc20d9409a826b1b02247c0da91c51cfd021e02b8d21010e32ec21f8135006a2324175882e810f0dac1af8057041e097469085e50dc201140fc8d8d042234f41f68d8100ea027c088813b010e33a20fcc36b06be015c12e86ed043208440fc4219808a1dec3ba87770d9a18643148b1701a63bb20fccd3d00ae34842f2836b06ca099c14784af1b020c4c0fc420f8dc21dec1b583650eee083c65d8219062604dc11c86290dda12bc366825984220a3a11cc2111b1a015c690836b06ca34f41488271010e2b8c4668ce90276335210cc36b06ca304437682111b1a34f4148827117e5083e02b8d21087e00d460888c90dda44bc6c688e10c161c3a101c08100ae0dac2b5835f0aca1dd43bb825f093e080c6c28d211b12362c37081c90bd6090c10c8c13182a30344f986630902335410782231976064c01a8d911192183439691f8841f084410742199b12015c6c58d850dc215942b5849f06d60d7c12f843f0626085c65d82e51b2204dc306821919d212bc7ff86f30511086633982111a79083e7ff8d3d162633a2101c5650ad6127c0408057040608e43038259043209cc0028db1041e09ec18942738032086436e80570ef61de423e8431191e083c53486f31a66176c31387531a69086600c805706d60d7c12f877b0ef234b46d5824308fa1b7c6068c1913ea106c37982190bb5096600c85650ad6127c02b836b06be097c3bd87790c12176c12c8d2d1b56090c23e89f484b3073c306861104e6350423e8a688473020410185650ad6127c02b836b06be097c12c82390c1a184413982d508fa30341218d350326346a16acdb303263502139c4310626085c1728db284b3015c1b5835f04be02041b28d2d1b56090c23e86df181a306420d86f30816367211cc5e90aca15ac24f805706d60d7c12f86dd0472107c2188439000a0a2c65f80431192209c41590ab11da09642418cd91ffe33b43b982111a81096614592270422193c3b98d4084731b742f48057041e001423e80570eea3d0c0208dd319f1083e36e85e90086090c792420380ae1dd46d68d2f1b861b8402185f10862080c1078f3b11c244bc92781dc841f183430880030326351a101c0191b86015c3bd87790c0e373c10186090c22176c0e78d468407015c69785f100863cec4708195a21244bc302871703b90206109808082ff0914667408180721dec1b583650eee06540408623095e1bbc14786cc810309cc02b836b06be0d942b287750eee0874040829104be083c1018cc71b7636bc6e6817f087a1b7c4f882591821080e02b82d5047234ac6a18cc1040636e216ac057000a35046d6824304e21b4c16a423980ae1b6411c8cb519663314138824305ab2fdc4f282588473015c21e81350472351c69782710c2e017c288931684731b642b5856505aa366c2fb8643093e466411c42d580ae27c4509824304e2346a107c21d00ae1ddc6ac8d391aae34746b08cb71abe185c02f843d006a19342f58b1b19ca01ec48882d504ca359c10782fd0eaa1cdc6b18a7d0bea366a17ec1cb237e28cc63388350e5a485a107c7790eea0cf49c1820e85ab015c68e803500be15a4293886705f238dc04542738e9e028212cc6431b3508e602b8d851a7a362c65d8d211b1a080e12185b2832b00e40ca877b0ad61ddc258861f12b505fe02b8d3104863732040c6f122e100e60bf8da7040600e46e58081043a33342138db4840700e46e58081047200640bf8da70072372c101877b0ef21ddc12c8ddd0c3e35a413985db14fa13e43bc8777147109ce02b8d370bee17cc6ca8c451bad09660bf8da71cf635a211cc2131a9d080e01c8dcb02fe369c04080571a6e084c10e8d4f199a35a412b8035112a)) (q (ReplayFast.packedGroup 6 0x15943ba87771ade1b840b18cd303f21b040bf41f99aee0bd43058ef683cf18cc09241c58eca016a0cac02f00b6064c0ca870d038106560e781951ae220c46bc8435022e18046b541958eca36f410b8019039e1dec3bc86010bb618bc0fb4193805e015c02d8633044105fe1e485a50fa904d66b882d31b790286050813517fa199c60041358cda19a462840a198a6300c3358c5480b700e4017805b06ca0d7c1e4856b014204d445c874f0dde12c209ac36506be0f242b285a51d3504be2f980898de21a5202dc02f025e016c02b836906be0bb46ad8d7306ca0f241e08b6c80b704bc09280570442011c039809f00b636246ad8d7307820d941af83c900ae34b41b5856b0aca36ac9ed813b19b60974250824108fe301a02dcd5b1ae60f041b2835f0792015c696836900b6052c1778bf9026a090c044412f80ae34b46b98125273a088403982c905a204bc68141359ab60f0402b8d2d06d60d7c66d825d04822d0a097c04706be0d942b281b3029a1ca404f88850351049602b8228811307146e1408180ae3472017c0890102083c0978039010200bc04481250ad612d403780ff013e34e46ab8d61009601146a9922119a104be040802f1ab504966ad8d57024a016421f843b086232dc6ac8d5305ca44dc8da41259ab6015c68e8d390c22355c3bc81251aaa04bc40a8c5b215613e446f85bb0e1e359c36d87531abe09546b1412f9ab6355c0928d5500ae347469c87790eee0be48768d670eb21d4c39c8d591ac6095c111888d04aa44dc8848d5f2686354a092c365081502260448365036a0d94104831503650226017808101121b546ad4089810200bc9cb80571a3a07246b08d5b0c1617946ab8089039e1dd408b82110e1e32dc470912f024a00d40ee8d530c0217f46b18d5f0de6193464f8a750e21049602b8d1d0e1e238489785e50eea010c7a1847d1abe07742fd8e6f1ac502e618980b88113356c6ab843f042232da02ccd5b1aae10946aa402f80b200bc044804b06ca0852044c1e7005d021e6788ced084a33aa017c05900b6020401c8057010e02240978125000a3b146968d2f1966348c09a80610b5e00bc71e412580ae1ddc0bf8125182a088c0c988e111be44bc8c288c9000200d42488cbc8327064c6d68d970dba183c38741938dc218f43878733032636920bfcdab1b86330c6ce81350bd6109c3f0412f80b61dec3ba85fd0d2a1bb49cb408980b6015c3bd8775011217f40e286950d9e1bb409780051966348c6678ed91a6104be1208cdb19b232bc66b813504d5022602b8101032a04d40448d2f1b8648ec6cf4089832a04d40bf805100ae090c36f8d2d1a46018471e408780b2020401c8057010e02240ca812f1a5a090c6e1419580ae32cc1218cc4825f00e40408059010e022408086e1087e04d4097878b161904be1b2840b0de504061458dac8113100402b812f0202001465f803501122322080c137025e015c02d80870dc2065403d84af0de62bbc11186311172040419f911e832b04bc02d8087032a083c00c82f50ef61de4774860107d10656370843f026a304457490bd0de504be097808700ae34b46d58dc319861b7c2f58135006a45fc415885110da0ad41de870108ee13542cc8e9a825f021c02d856b0aca12940bf812f1b56370c6618cdb0dbe120409a8c1915d6480c379412f810e05fc2b2856b094a016c02b819503f233146578481025e27d43008117044507e6370843f026a07e2097c6e102fe015c09781f9087e0fa20bfc057040605fc69742038486090466e41f98bde480c57441958802015c0028cbf19b21fac044c827215602246a081cf022e18040fc408980be197a043c05b00ae1dec3bc87750bfa1a5434d8e8f0445016e02b836b06be09740e2820a80b3006404080570ef2080c0438d2d1b5636242f88089047a06546618433026a48b43f0805900b6017402f8d9d19e2344c6a284af062a073c318911f1b8a19e408086d9161906561b5835f00ae097411e8d2d0be2010c1088d4522fe209c10c81951b39086620d90e4832b01141b28075013e04ec0da40898102021c6c48dab040600e41b287750eee065420d8433085e36746618db700ea02240f682f5043208e67cb81b2843315ac2b2877523f6086425041ed8dda3072044c36b06ca07b414a86ed011107b61b58365095e3eb20cac081010e362402b8d2d0be2010c6d5820300721dec3bc8775032a36dc0f6869b08ee3bd444487e903ba0b243908dc709ce0b243bc87750e4e325438a8dc683db02046db80571a5a17c402187750bf6371c8cd88890fd239bc0ee41958eea1ddc0ca86cf0db237147c88c1c832b0d940d981b5026e015c696816319b6010c3ba8777047237140ca81ed08ee0f7c45542398dda30742d88b0c83db07b40cac77523f63ffc7cb8cc30c2a3672043c2030072015c3bd8775010e00146c280430be206546d7860b0dae08e412c8e0305be238423b912f0d3607742fd8e6f1b61096618987790eea09ec8b98db084731b5c02b80051b0a010c1b5835f047a0974464882b225e21444708e03062610e465f804500ea084404f8d41022209c415841959b0a015c002877b0eea1ddc3768089197e10e411c823d0d3230749b6847704ce36c477a888121563d340ca423988721bb402b800500861dec3ba877721fa232423b88270c32) (q (ReplayFast.packedGroup 6 0x34cc6a58d630482090c6708dcf261e04bc23b849b1b8e363c30882de820302241af83cf025a425c2e385d901121dd439085d50f9a1a5412281731566040436f82d7891e358a122c5c70bb21dd4390848f1b9d05ce2e385d90eea1c840e686690b6a34cc1218d62825b425c2e385d901121dd439085d50922358c6f0812d0f9a1a544ff8dcf0dbe36c2096d0970b8e176404487750e42124450187771412378401789e913f61f3c2ba85950c8e21fc9ce890f067e426435389ea811316bc044812d02e625c487183c7043a197437c847e82e704b4044865d0b9e171c00b802507920e240b98a03273a0b5c4ff8667048a27d216bc38513d2280c1c489b7273a073c0e881d307a23a943e186ef13f643645048291121e16544f29099074e39143d2915f13d505ce1e4812d01120dbc1c2838907a226ac33485d9273a4e0c16b85cf0b8e005c0e680250b6a19240b9809d01b90b5e9ce81cf03a23a943e186ef052225ac4bc899f136216540c881cf03a6123c4ba83fb045a0e9c487907f213225f48af87a4848b192404e845701ba128a0b9c173048e091478c41739c7e090c727412d811204b416b83850b8e1764390848f039a3fac0b98f7085af04b41e74173848625c2096c1d103a60db41e392ec81130224362892a825710c47a14089a1c60e2400b802502220374095808908d2392a044d0e30712005c012811101ba17542e3801f0d2a4c3c0b9812d093a02247da80a7013d022698784770baa171c34a86cf05ae022462342d7839a00142f8803b039e3dd40888017003e3f1c30885eb1e8505ce0e68e3b21c60e241c285c7002e00a42ec849d0b9647848b08e4302e61c9c7198e4f09da0b5c51445cb8dda394a095d0e30712172c00b8025022203742ea85c7025604dc2f38695261e1b3c23b849d0bca1bac2f48e5a8bd7106404f45e9826e073c0958e410c2207340028111002e007c04f8419014e0b7c72a45e5826e073c0958e4103a20a4472f8271143206ec4dd45cb802e009408880dd0bca172c2f3c12b026e39722f2c5d50b8e1a5498785db8f9a4dc22e5c017004a044406e8e4b025a3f222dcc1d103a60e1c1b645b5945e1c5455945b3875a16be1c590e28b4725e40b0896a8acb0e1c00b81d1039a009492292c8869f245c48d84950fe64df41a783c28a8b42448c9452787260382288c98109f706e44b544e3944629649cf8a4489ab05dc43844d38baa171c84783930d264b22268c2a5055627fa258c97906622602252c775072e438a250c7d7221512464f487151405123e4bc87151355120e1cf847888ff269433489aa88d325ac0588970887319d43cd835906c6442c2b1865a885b079c3d9440b8e821ec21ffc6bf0f7107f60fe914687db01dc03f81fa87d32c445758aef0cce2bc21efc40d162d0f2e07f81b086570edc07e81ae864f0edc169432386e244ea190c29923250c4e3e885a8861f15e41f3848c8603441c7fd42fd8bea443208fc11f0f390bd61c48589065a0b940d342eb8e821cf408b42e585960a2472840db8b1e1a4406d87aa85c70eb49d942d58f8a0ebc3ce42d3836a001c0d942c78b0e1e7408f879a85631c5419b91ec852b1b1c3618116806b00d402f90ad237d0a2e21284cf162a1242144c0a5009a001a13dc1b506b206a2139c587072e069c19691e5036a06cc0528006823f189c8858651023d09ae3288629022d09663bb83bb1f81095e1fa80d709410066028923d07fe18043c940078032001a12ac019252108e600c9388846f006411b421980324a7a10bc0192565061e00c8186842b006498c420f80324c8a106c0192669082e00c929c8407006493c41ff80324c120fcc01925ad07de00c91a0820f006408341e780324a0a0eec0190cf1076600c867a838b006435a41c1803247720cac01923a1064e00c91e882ff00648e640c1803203020bcc0190d5d05d600c86ac824b006457041238032123a08fc01902e9045e00c85da805b00640164067884a37d403340b98c3a01b40bc921f0e1d021e10687f6805f00bc0c9405ba1722e4201cc06b01d500be01c802f022e015c1af83650eea0da402d82ef0b964a9488f8073a38a152202dc02f00b600e43ba872306ca202440784d0807300e402d8633005e049202cd38524c500e601c802f022e016c02b835f06ca0da40398059079216c432982ed00e6015c1b5877906be1ddc04f81ff03fa01143a488f504ba347c6bd8d5119a6090419040598c66048c05c804b184201641468f310de5016609183650c6602e489b805918421b3c02b836b052a021c376811f02fe10946b780051b6204040ec417f80ae35b46918da309f6367a0b1c4dd026b15ec7b241238c620d9411c411780b600bc3bd8193039e045c0fb81c10bfe05fa08bc1950326073c02d802f02c6361c0bf8117026a22ac4708d591c0636ec2578da919de1b8409184d3038211f42fd8db8826b015c69580430bca44bc92481dd026a17ec6dc82431ab105fe3bc87770ad224040fb416380b600bc02b81630eca347a0b1c193032a016c01780390ef61ddc0e28d6b1aa2079c0b1817f0d9e1b5c9928d7682ff35446b5817f040635dc0fc85b519a5080e6a88d6b00ae0dac2b5835f0aca1bb46b78d7504be127c121847d181905fe3bd8777264a30dc6bb82750c1616d46738ef719a5058e6a8835f06ca) (ReplayFast.packedGroup 6 0x4bca11cc38f047108de101823689c70de465343538be63292192c381257d0b361d1835283f3074c0fc42c787160ebc08fc7bf023e131a157c7bb258505e60d981791cb1099e3de82c681bf25c406f81c78b9a16ca06fc0df04ce071a138c16d1285099e133897484db16bc4c0426783a2446a0e3c0df12e2134c1338695038e25d426982ae84cf134c1c381c7a74205b450740df92e2073c0e881cd01be09c41338591038e179c52c89c3032216cc34a8a5f06de0e343b78583064a18f413080af01a629142718667121e24647d18f6f0fe209a4136819b059a21aa31ec5b314be07340e88591138629642ea85c70cba1a4c90e890f21324dc45298ead0bae29922f3c5b302d9071e0e681d112e2099c2c880df038e19922e6c3950c790ad606992ce838f25c413381cd03a21644065816d0b321b3c4b8826702220ad44298825038d099e06f898101be099c13885af019642040b6427181be09c413385cd053e179c49881bd12ae032c0b645e7839e005c00f81cd0726423c96482df0c7a252c32e86f112c625742bf93490446243c84c87d321a2027c971854312a9173606f827104ce073c0e6894308fe297c2888393211e4b2416f8a450de229942bf8223074e1f4c16f8a65128611fc52f8017003e173404f45118a22250a133c2670d5a29642f3894284e309c42d982750d2916ce0e881d30cc61872138c27104eb0d649354271839a07442c880df0b9e073c2ec92c904ba0b7c31e865d0de216cc1cd83b302da270c5328a5f14621d2490e8737121e42643d1827104ea03fc74845b3839e07340da83cf8276088a06fc1d1039a0e1c964825d0b661a1c34480df1f5e1bc40e881d3079e197c1b643cf839e07348f5802e81bf19743608017004a037c7a983cf12ba258c4a08cad0f9a255c6f7894e879f04dc1d683ce8cbf0f149ce43cf839e16e41e786ed1b5e09c46a045b3870e4b2432e86c10b661a5426986b50d5e487448790990da63d4c32f46d38546269232fc9590cbe258a361c1011d7a09bc7d246c183a2074c3bb83af06d91ad62b2895d05462aca357c9310aca0a8c4eb46ad853e0a844ac461d8eea4ec22e6c5890b4a069c2a18a4b02b61edc52742af84ce073c00b81d1039a173430e8387055e2904017825d1c4e106423b849b095e073c0e686ad1a52346c87e8d3c8d5b348c87e8d808b230e4c2c846958baa171c0e881cd04ba492c964467b86e60dd44db46638cc616cc32d85d50b9e0eec25891a50d9a19ea339c58f0f26171c2ec86728cf7161c00f80290fae16941d983cb01fe063c33cc517096d198e1ac86630b66444c3324673a65a1c92332c5b5130116e62dc80888cc7196c2ea85c71961197e99489408a8b0cd42a2904e8cb711fc495464f866a21f22d1c65d0fae3e0223fc5b3130211fc2d1464d8e6e4b4a16dc331056e0b6a31ec68725910a460e781d1052118761d585b88c2b16543c845e785560a8c507447f822200942c385e7072e11fc06587c7258646da23fc5e7094a0edc30a83bd0bce0e5c25285d50b9e176423f82df07661b342f58749134a26c44ba85e90d4a42248068789265a0d0a23fc587022211a423f86198a86169223fc5e708fe43e405783970b0e1e4c32e877500521764272856d08da26344d88975132615e458c89a48c2b18543e589808c2f0b9c1a146158bce45dc00b802913021c0c8e583d08c1b02d48b44609901615b22f3c5e70a2207440e6838b04ba02222d9c7750b65181e39b85c48bcf044400b802501ba037c34887750b8e005c01485d908da3f7416092430a86139490a43998b0e1692192c16d14450a461dc829085df0e341764173865e0c920b6c60702e6171c00b80290bb207340b692b082e70bbc30383bd0b8e005c01485d90e4205ac1cc860902e6123c1228d070766438a177c5e7077a0bbc30691c502e51836303838d25690bbe4d5860712d60bbc304c5c7002e00a42ec872102d6123c3044607865e179c4b583bd0b8e005c01485d9037247144d5897d1256160c1ce85b112ea0d0c0b6871f1326181c3898971053230aa2f3c5e712d606e4756892a8c130914766460783a607348dd41fd867a07f2302c0ff0f590bbe2c1837503a2074c0e6838d05de0bb4386815b0f0624643f8882304b917ee3f991928bcf25ac2f385d90b9e1d1c0e781d30bf60cbc1d983248bf726ac4d8899907420dd40e881cd10fa3b9c490909b243a0fec32e81b9091e24ac84985b112e217be14c89748bcf179c2f5c33512f9179e2f38abb154a28fc39c85cb1539179e1d085e71dce26622f4c73712f9179e4b58921213606e42f380ff12ba20144a745e7803e00a40c781b08bcb1f0493345d38e5638b22e5c57b0e2614c48f645b592d606f44cf45af9256168e0df899e89db27ec14c8a1889a3162c8de42918d7e0a42258c1cf03a20edc7ab44a38b2a1e9a248c771045a1a94181447f8f7a45da234c5cf0b8e073c00b801f039a027c324822285bf1ddc1dd90e2848b168c4c942438a32152a0d5c58f0355090612084d1126e0a9c4ac42419286296415489ec82e712c44be412f825e279450782a7143504be09789ed054227fa097c299053a2962096c2430f09040634f85d304ea09c47494089875a171c2ec80890eee1dd41af90970e4204b408083cf0f9e1b3c247802f08321dd42ea81cf039a)))) (q (q (ReplayFast.packedGroup 6 0x8cc1ad82c304be437c027802c85c71a1c3dd8f8085bf0cd41998b6c85af01ec48842d38b0e1e4a163c04b08ae3dea14ac18703650a461b991e6851315d44548e4482f716240bd400788da16340c9827506ca0d7c0d98007034d09d649c856c84e30e2417141f5872e379a08fc6bd0d0e1bd200bc3af0716162c00b406584de01940fa4017802e047a136c017058d05e600b817884d7005c1444267802e10b2131c01704d5095600b8294848b005c1754243802e0c9a120c01705a508e600b8266846f005c1724217802e0bd210ac017125d083e00b8262841b005c44240c3802e030a105c0170bfd001e00b80068407005c12a41ff802e08e20fbc017046d079e00b821683bb005c69d4187802e061a0ecc0170429074600b820e839f005c10641cd802e082a0e2c0170405070600b81fe832b005c96a4193802e07da083c017020d063e00b81e682ff005c0ee4175802e07620b9c017038905b600b81c082d7005c0ca412f802e064a096c01702fd030600b80c08247005c0ba4117802e235206fc0170245022600b8116805b005c016406980d2184a014c0170ca2189c621402583722c9200bc12f02d6005c01480251d5a022425880df0bde16643e980df14be3c1c1c0857514ca173c2ec81cd0e9228c4722873712423dcc84d812c804b00a400b816b025e07440e685910baa171c012816d071e496c34d87271fc505b62e385d90e4205ca012c5990112171c2ec87d30fb20b7c8e78025071e1c84247816d273a0d0c8e2854b130e3f5a0b6c5990dde4a141218fcd0b3a3f5a014c0170b3204bc044826c803f0e9c7244017825e02240c7801714a6007c3978956803f07440e6859109620a4200bc12f002e022400f4025839e073432391ea803f037c25883c4802f04bc04485890b52037c11e82410b8e073c00b801f00520734012816d0c3242dc921809f01c2088c3788f6c82db04bc04480df047a0904868816d0c8e15220b6c12f011216242d480df047a05b412090d102d6073c00b801f005207340128223013e115422790b701c2073c98e8f6d03da47820c7c16b025e02240e78017003e07344cf8589048a09d416b81a721a216a413883cf0446027c30c86df067a26ac0c78980879f04bc0d3802506721bc49648f6d25310b5e0b5812f071e0b5c36f85c70bb20e3c390848f1d950b5e097827502b6149c236858906be0d6401485d90ada24d4272427584ea04bc044816b0b1207440e68591096206a4057925b0dba43443c5809d0a921b544d54271839e007c0e68221043e191c3294245825e05ac04485890b521f44756816b0bb204bc04485890b521f4416f838f0eee00a423486190dbe139405d8526838f1f647f1416b825e02240e78017003e07340e384a5072e43e40b583bb07660edc1228f810ce61f1c110821f0c8e1bbc04f854d027609c414882d684e3022413880df078b17bc4c0427192ea4cfc0e783c4848b04bc0b584a5076e0ecc1dd914b21f2071c04481cf002e0734012868501c2211c122939d0446185c04e813b22ee1bb42a6827105ae4cfc4ba83c59bd63a5a16bc5cf0bb21d240e78a19155e181c51d4271838e009409790f9002e05ac34280e1039a073c25283b3076e211c1dd8089048a088c04e939d0a9a452c30b91770dda04ec2e785d90e9209c4148c4ed14a509c60e7933f12ea37ac7598eaf0ea63ad2122c1c7004a43e400b816b0d0a03848a58089039e073437886eb0c8e45dc2a68617043e04ec12286c312e909167d88fd11fb616749ba416d84820a4449d416b8cc61292044c5c70112071c2ec84d302d60d04390823d01be05b40b9c48f1fd505b62e385d90e4202241e282d70bf505ae04483872592073c0e69314825f04bc0b5847f038e02244a18665108e1cb20b5c12f03a207340b6851101121ca41c38565047a097c6378477093605cc1a084690832171c2ec8721002e00a40b581cd048a123c76390fd1d9d05ce097816d0a2202241c38f8c82db073c0e6816d01121ca41d685b9070e3ebc52086951ca21bc41e7416d930204be0b681c70cf609c409784b11d5a0ecc8e2897112ea0a640b9412f84e23ab413884b1077a071c2ea85cf0bb21d242da8847025e1b344ba89b1134a17a4995427189f60ef432d82708e6707ac933472f854a037a396c66324d51ca60e881cd249a0222393c9ab12e219b44c64711871e496a387c22d26811bee068858d0dc303fc13d46df802e00a40b846dd941e27b452f8a45045a0e0433687af1ef11b661c08f790cda23ba36bc669213d17ee1c990e28bd715d47158dd483a70e344744173936226642e781cf0bb2074c3a3817310f9063e4cc8377003e00a40c7897d239e26c47c886ab12ea24a42f585fa8dab47144c985eb12fa15ec389839d1855149e2c48017004a069c2938e628da7245448d885b0fe63daa365c337185518761db861c83c7078c99746c18b161e4a35ac4f923e11abe2be816109e51ab62ba8715231e21fa349c3972771197e2fa85f30f29046601b8437023118f600a8011031d142e2cb850a89a7071c26942578b1a095a2f3c5951eb917360b08cfa887310c44e94325853a0c921ffc7bb087109ce2528272859f0ee41ff427d87521b2a13bc0571a69091e1bc82ce847f091c11f41f384fa09da0e5c1cb03e516ce40492a286071dc418145af8036) (ReplayFast.packedGroup 6 0xf5c1ec85970e6a22fa00cc0190d8a24b40d0898f132a037c00c810d0a5a0f541ed81990af20bd445b84f102b61c0c1ab848f05c90d5e15d89dc85eb037c00c83d507b2226424380af01660d5c4b641998af20064086852d07aa0f6c1ec90f70c061974386819881bf037c4c481a1097e263a0d0c995021a14b40d084ed03420b944d688b711160064086852d01be45541ea83d71312269c265844285cb15f400c810d0a5a0f541ed84ef0e1a180c4d641a1834225b215dc3d507b60b920d0c217003300644c1410da1a200644c181a11fba0d6c0869133134e26b4252898e821b06847ee810d01be27244e6913313b20aec32e866721ee277215dc639097e0f541eb83d9090a2284437888311f2111409892648343068415d913313b242c455a80df0b561f3454c855109d90aee00c80df138a290c52d84a914c2293429e84ec83433f7400c80df03420aec5218a470b4a12f42c382f514c10d6e2c387cb0b4d0aee362892c8343006449986c5138904362b785a7003204343e589c50b02291a086c35b13ba1604546401989123f7400c852d0732265200cc48900323f7406f8548803300644b680df005e1b3c15d80ff037224b200cc019131e037c288802f085a18e4367858903420ef48478fdd26e211b43e8856d22a243e48a591e502a2031c01685490d9e0ef48bd8165021a171c15589048b8f0f541eb8fbf06723eca288c42d0b8e14444ca45c7934e42043e389ac834300640d085c7229e2a322e3c1a1003210b454085118a7a0baa244c019131d06860d0852d1fb9068628880df0b8206848f042fb85f619220d0c0df0b821df421681a10c7241f41ea83d71fba3ab436384890996404446390348b8339642579272834341f42c285a5229e06822dcc16d0361127e8e08fdc857711b42c2856d0b6a48a458b84130a3a0d3436685c10ca248dc15d849e8b6b11b42c29277021e48a458b86c9024e1474017856c803300644ca42438726447406281a701aa090a254c587095116461ea83db1baa1c648d540198032265406f853d1311154629e8a7489531f1c2d341a18a5a0682244c95105d6257a00cc0190733269c42382eb1359068654c82eb15690666242885709dd00660d0819901be00644e484bd229e27847c889bd05421a9431c86e711ee426499492ef138247144ea4019834209cc1dd89b3034243e40578273076e47942c3847701be12241cc82a10032169405f83cb02da152200cd1e5229643e41cb877507aa0f5c9bd86bb03ea4a640ec8ec308ea15b428e80191f650e661ea8a1513ce12f41cc4489834209cc1db847701be3b94254897721f2031413983b3077647948a5858701be1222254c4bd098a251a244c97f07aa0f5c244816703fe1ed40ec818900fe1d2c39b901689131a9415083352652249449487ef0fe61b9c937863906e228920d0c489033227740d084a90af22a6a0d0c489033227742c4889d114e42640d08551140a19ac1b9859104f63e4407f8a1f0c1a257a2c8ca05015e3e7c7c88a1e8aa316241c9911d018a069c06a82430482287c1dd83b3157a4ca451e44a981be29e425e83d507b21214243866b015e447450244898332037c1ea83d90cce15fc1bb90db0952245c44c8485091a12f405789c9128e11fe2c486e0873319ac153848924ca21cc47f419981be06644d68667073226220ccc3d507ae161c2d2852d085a12f40cc84438c72110a0ccc52d0b020f541ed83d9112e21bc4598487033213c44ca442d81be262217ac3d507b20bd21ccc3d507b212f447340df873211fc36780df077a15944cd80df077a11fc36783990aca10b42a889b28acb150c30c85ab0a1b161c3e8447f88fe0e66756839888ff14344d9839901fe11fc293c543081a243223fc0df07420e641e5817708fe3c1c5518a93146e0bac93187370a5a243c97f860488ff165c77384fd08fd14362c383990b62169430c8847143a14b45508ab9074e142227dc58907264474269c26b034d12a61bb857f09510e6627d850d09a60e6486889dc89a7143427d84d30a4d15461d085088a4f0e644af450d89f614344d98511a29e26b2286c0df0742150c296899b0a130f6c1eb850c89f713ec29685088a1b1cd4773859726c1142606f82eb132912a61ea83d9098a199c25490da89f724b426990d112d913de19a84f5853e464a269c1b901bd0f3e401939081bf037c49686c513050f165428f9913f1037e1e2898307aa0f6c1eb80df0f8a0b5439583cf210616ac2b7858913a214b42a189d5059605dc28488bb13ba1c4c45884ee879f0f3c16a872b0f8a16ac296854309a605dc8e744d389a6123c4ca44d387b60f5c45888bb0a12266a247c58307aa0f6c38984ee879f037c4d643c5891e260c4d6811109a606441c1899509ea16ac7ee85a50f9a15842b183c5079e165c4d384a5150a471471693011f224bda27ac52d09db160c1ea83db100a1c4c8d544d3842e25b2258c7cd275112961ea83d9098a0bd2247d0b1130511fe1ed83d70e6a1432234c40d24564c02216c99b0a6226521e7ca9107060f5455c8965098a02cc62c43c58ede0f6c1ec857b109a4d621afd3010f5238b21adc5830afe2732193c66724390bd633388e685d70f541ed87130af646ac93142e58e2615ec27742c389ea154427b4035860a00d212fc2bd067a4b1c795802c809f)) (q (ReplayFast.packedGroup 6 0x1a94150855f24dd12e62ea82810f962b443398bc503762cca0cec69f0971053e011814f033919ce140858f0baa1dd41d690b323ca176230bd28d1789176682581948bab2b4433982810baa185c87c85d903ea1aec9bd8e350361185e56886170ce72e5c0dc8b328c2f0a042ea839515a2452c0cc8511172e1d2c06586d50ce6423c5e38bb116c22e1c5e584c50d4a4ca439b8335124a1fbc372865d0d26185c80046dd9cd63db205cc0430be202e22ecc46d0b0e1dd4868914b23ca09d42ec81708dab0edc139425b84b64eb20e7c46d04b6073a2e7c6850d2634441cb858b0f5611b47b6825b0c02071443485cf23c11b2e06a802c8bab1754568424d816a19ac12646c3a51a151c7ed45d58baa2f12357c0d9091d1a6e395875925024a1234accab0e6e31aa33dc31b0e0e4daa339c673185e0aac61e4673853e0a8c64246658f9a3eba331d2f51245196e2e188328ca7439c994448787ce121a309c33524dd174e1d085d289d713ac46d460d87ae44022d3c72b0859157e1a4801e85032f242698ad104fa0a045d881b91666423c5a582a50b4e2f2c1d08fdd0bb22dd42af8bba8b4f0a045d88e59239e41f403b8bc7039a2dd42d382811762423c5a58669054a120a140c57f03722ccc3068b4b072600642888b6105022e1c14f833518561c4c5dd460d9086169a1f9c3f31ed9090e3bc8f8280331624121400f8032003a0e5c019039516f600c85bc896303a477f4281873e0e745ef8c270726144213ecf91172e134c13e85db15a22d845d883ad0962210c5a5427d95a2134c5cb8b61178e18342c282a3042e2ccc72880e921062f2c35283a71fba14b45dd88050e26243c48a9099109222d479f93290f460a042ab8b870e5607bc357827d16e918365b08ad11762394407485fb0bfe1a7c8b28bca8c0f199c98546038f8a4dc22ffc6a50bf7199c26282a311e61b941a483452149086e10d86f88bdf1f0496245e98e021f8c73145d9849e07342a4800708222c5a2aac38f0a21134e2698bc4848f426c3b79349231a155412344d389a62b442eac1bf172d174e1cf8c3e8b9f45840f245c788ea4c7a2d3cf9116c1134e5e28f9117920eb456884d316c24ccc5e382a317764a342a38713212e1c8c7eb44d397922b445e581bb1666169c1c483ad09862ec4880858d0366134c0da45a78b2a15d42d38b7510fe246444d928d0b3d169e2ca8bbb1ff6233c84c86a71e922e1a2c8c809039915f638a86ca8abf0cdc58f45518b12420a288c589065a069c026850987663fa414a4505914a1cac96e4285875e0a12278c17f009d13b61d48cfe89532044252d0e71c8908e61ca8238891f162c1edc6910f5509c61d6877504e207d40da41f78d0e002c2c5936708da0b0412d860101b207140fb9243081e47821ecc377054223ca1dad285095e0d3206fc3b50e8a10b200cc019094a06f44c1848f003212940dd83ad01be49ac4b240df81be12941ed83d90032476c4908e4512fe47144cd40df803212942bb853501bd123e7568019094a06ec496448581fe48a21ffc6b107fd11a63ec815280330064252444588da0f7c2b6825709c2064a1fbc16d036d0d4686782da82970e5c0a583f706a206aa1ebc0c701ae00b21eac5f50be61a4a0bcc3bb02f10bce3d287a70e561a7c234401985e6006217ac5d30f490bce29d89948343095c003c105000d0066179896d03421294242899b003224b42ca81bf13060eb47288809036626540c182f512f607344c784c30aa6111200cc01907aa25cc1c98e8287ab0064636898f0aea16543b883d507b60f5c1ec8f790cda154c48789170976213444c8989091a10340578d991afe03fc22a813e803316543cf87710d8a006402a899505ea25ec1ad80f9036206d40c4816d06c6083487d401982b600644ca42eb81f206c4175827a80331df400c83d5091e1f4c6c9448585e6266c4b68485091226b2242c9ad034212944b684a9130612140df91511259052e02a814b1e621a4a242c5950ee20f541ed83d909da263c2b9859f119e2344426886f090a197434992571b0513b64c784c3078a24b2254d14b12d9129600c89a0891f0f6c1ec857b0abe0f541ed857b09e10d4691e869283430bcc4b681a106a226b2244ce51075a43e48a5826b03650d461a8896c878b163c07f81b104f64794175c0bf02d90aee2c7826c834300640d08a9f154e15d41758a51075e202454982bb0e26164445a8a2d122a07348c583c5150a199c60f8aa085d70bac54941a19366068424482f5132912264ca857505761c4c45a89151bd239648e7818312f611164b98443a612064a216c79d0f721af43ec41a180322ac421681a0859f0b3c3ec442d803210b49998aa8885b0064216857b152d10b600c8a9700320aec38988b5122a37a43bf89fd0cce423c54343999ef20a6485f435b89c2060c0b3908c86af05dc0ec41a183422a5a1a5c1b101f303e407a802c85eb15ec2c842f392da00644d082f30ae22652179c0191342164c1ed83d705ea1cac1798357135a0f641ed88bd0ede200c1a5909b102226521abc0df06a306644d942f581be26cc8e78177077600644d0859307b60f5c282910311a6167c75692dd125a13344d342e581f2470a03ac0751e5d068600c82eb14a906668e790f9229609ac72c40df81be0d44284410d8a9216aa06fc77107b6) (q (ReplayFast.packedGroup 6 0x12947bc42eb81fe0f2c380827b0306032417543e9a38a2e4c5ce8b9f01be2dfc72280ff079624840c1818921360d4c7bc8b4281bf2e4c2618ac8808b103410a859901be3ab43948103008a18d434c83e9120a3f8a394c59901be1c740229266881b2e4c8e28729042a12ec261872f02064b2c5818045199607d420692948e5f03fc1e5872f17211cc61e580ff0e5f10342598475028a02640b6472d872204b43cc4729842a2e4c2608b9a8e43158c980471d877603fc35e891d25b91856563861515811bc614c8b4e8ddf2c8c30a8b288dd72c945b3832716c91b861c8871d0f2d19063358dd08c2b0cd472285b9a122148a10ac5b9238a08540df85c1093a2b342b991c5158e066456c85c707a9170607f926b07960d641b181830312083487d81a302da011c09e45b9842a06f49658ead16762cbc2b991c5165238e41ea456782da06ca291c373064112760818ac3158e2b045668ad7066a0e661bb839889171fcc93743538182050a1a5c35b0696032405f80f90b710d2e1ad83f7069605b407c810a842b47141a982151d5a2e7a1fbc38f02d2068a1a9c21506a615dc2b98c81078a2f921a9c35316fd085610a8ac887ab16542914215808a08545c98b7f24ce15cc5cf83538b2a3914493889b251e167a131c73716fd085608181bf16862e4c5ac8b9b0cd618545cf8e59259606fc0fa8b4303d72e4c5ac8843173906b60d68c3305522fc20d6c2a30536302a0d5c33516ad042e0da8363093a09ea024c2ab15e60a945fb4045808a040c2cc8049020a042c10a81eb03ca1f4c7ff92cb03ce06aa022c343008a16640818049042a098c0d687d284c7103435e92852116091432083530de50856024859902061f640d6c1f525950126022840d0b32040c13184b703f612cc35e84750e521f4a022c6eb0b3206b402481eb03ca1f4c0d8810b013e4b2c022848a809306b437583f700921bc410a87bb2596163c34983d511b2159c25586e10a5508560d68599239e1f4a024c3f7021606b42cc82150092497c8eb43f7835a06c210ac0f7082a01220d6c6eb0b321bbc08281ad03d608543e941ad8dde041410a86ef035a062437585990fa610b435e92a70b821d0439e804921160fda377c1890dd6166437781eb03ca1f4c04f893f008a06ac96546ef8b321bac39087d30312040c39380490dde12d427f84750e534b2c1cb92988e4f03dc88f86b9096d1c8635e83bb123a1ee2375c599234a06cc2cc87d904c6041410ac2152595098e72c87d680930d0c02442279d42098a024c221044e012404f420584660812221c44302bd13c61c38f5287ef190c04442078ca2187c37586cc820f12b40834205840a081c1b642c58f5214aa103c2c5040e13c2056c1af03060fdc23a80ac8e134b7c3a293108e0310340fd46ed8366060c0c945a78ef2169c520453996be14e45ad46558caa1b322b4c5690e120db2372c56b260200ba205c6c70815041e9af81068dc7071420991e08dc318849c746df899a185228ad1c5158d0ed628a83b48c3b08cc30e46cba47e2b3a350d287159111162c684448be306643ec40358c3617c401a40a381461a4a347c29f05562d9216fc67d05be1a3a34dc1df21251a3e19b8b6a8cfb0b7c5bf41d783ae312c3898c488c6b13342618c7e8b8f14ec56745a78d1e19f404444f38e2613ca2abd1a308723524808412587420e9c7ea40ad831205b409280ac8a0b03142824525971e0cc45be42b383261384159852488c3451402384608a0b03540b6449d8ac602b2221c2330885122e02381aa84c30acc29541e183c20982221c39315550c1e06286ca85b314ec5e1422f87261584270881b034e03540b84203a2ee1a4c34387d682bf0edc0da81b30306041a0aecacf02b314ec26085730e26199c8c58915122e246445a88991136167c2ac855709164194743410382ba0e4c0ac83b7046606d40d98103155605b20acc15d045e080c728908f0912328c1d68ad7159e057c562815904f30cbc4a44203845e080c0ae4269875a2522101ce5104d2080c74a80a5248d09a606a9247008e1272117c22f02ba423c8e28ac9159a2b1c2b9827904d22b6416c815f15890b661dd8acf239e05dc0cc8ad715864edc6ea82a1121e2b5442e850484f347145638393036a06c41b1818303122b3c2e3802d23ca03549848ad703462b1438c815b056e0cc476e42698b2a4714563815f158a2b3c39b853b0fcd05668e28ac7056e0e4c38c8edd02b6069c0d18561018a03540c9816d14ba0562118c717120d08be0ae908f037e2e4c26191c516fe08c472c822f173d08c68478b93238a2dfc1188b9f07760664947815f173a16645b682df0b4e1ab2118c4c3045f1654722892711363fec5ca41cb86b64c240ec8193031205b409285c682bf0d6c221415d9f22471411e92cb070e39441d680e9101206cc84b83c902ee060c197815d037625a45928b29164e0e8c15b86df1676307c1428b3716721334151857510fe1c541be890f122a245c76e884910ba216c3f687ef0d420c2c18382d90c6a1cc434d8767007e18dc46487e90b79057655f8387158a2b1c56182b707461b7c56c828515ae057460f8ad482bb0adc52b815d02be1dbc1d1837b03224364487891710ba21ac3f7830b060e08ac117823104f209a4398820f0396197431b86e28dbf1cdc8268e448abf) (ReplayFast.packedGroup 6 0x2b67c880ad03d22b4c102c205189d0f668c9834706e22ddc0e58167178a13540ec42058be2054a056cb99179a2d8c150854f17663ab45e883d9166a0dd4056820512361fcc8c98f0726e902b65cc8bcd16c62f441ec8bcd17a22d8c5cc8b3506ea3c1c0569375091624a21ecc6a51d1612645e78377155a0f642cb84bd178a2e9c07f87008a9f3e445cc8b4d06e62f341538bb316c608b43c6879317a21a942a7830315a63c1c5c4479396c62d345d98ead03d22b4c0cc8843179d1e365cc8373179a19ac41f890f1f3e081405780b721f22cd23c4cb570e762d823bdcb290e762cca3bccb8d0e762f223a8c33f1d491d3639a8b4a8e831cd4599473f8e6a2f2239ecb2b0b120e4c0d3861902b62e543db85d48e0f20145ca420d871e48bc0b3820d03510f3e3b884dd079d099e1338876819f0d2c06746e989fa141a2a7c0b50cd6153c61446e186f641fa056cb9907423b9c5e280ad238a2d8c9948b888d631cdc73946ad8f22153e2a78b188d1b212484c822d0d4a0c0c773840d1706322c5d8468386622ca233fc2a705562b0233acf0716fd195e07f81428bb3150c966453b973e148659d81b915b112961ca868d03c5118625e84c515950ede5ca816116d90db616f83431f6106ae0d58b58804b2d640128ac2869b0d345ac868f15850d3615082a315910a3e14780b501662c8a147cabf016e2b02133d09b06ee20445d74243871e2b120f5cf9103d508d611d86ab046908ee2d88b60846b16c45ab4205979a2f3c57f8b98815749a4055874c84031ce4356418f8aea4d220bfc7bb07fe1cb42df817e82d71cfc0c7816b0dc105fe35b826681471dd474580a282e71f243ed413d8d8a0a02055c1db0d62456493483bb0eee1bfc3838cf306da08ec055817281f303fc1e584ff096e006c917807f03cd033e1c980cf01220fdc0d1816701f204f2027c3b3072608cc0274049809224120b9c01b0699042620085028123033c19e81df21aa0d7411a81e70122080479a404f809e090c341817f02e6391a027c23307660e4c86f8a41018a08141b6828f0212013a195c3b305e5080e386820285e71dd42c791e50bb2452a0ffc105030d06de3ba80a3a1f2479405180bf030e0caa09ec1b124aa04f20a7cf9117b9028e87c80bf22960e5c2c783b305ca08340ff814f0cea028a056c3b701fa06dc0c481830466030405683952231092e56081bf168505761b9837115c900ae7c8802a82b31c4c5a4402b80560bcc1d781590cfe040c26381b31ca2060c5ae8acd176e328c5a381bb045a0a6c1c08b2f26662ed45d784cd0cd21c4c84f8ec9268e1a7c37686330c7202bc3dc83f71742491c28c852108c10566179802b0cfe195c1c482bb266605645b3874116c905660158e51238a0bcc1d7880911ba19fc32b933305760e2408187670982056414e866b02ba2b5c5e080b50a7612941ee88ff108a1bb41bc92650dd2092c5bd8bab0c6607541a092b882b32d240ac8b5082bb210c0ae46578206131c3a281030c2a1d4438d44c7875e06cc0c18e510eee0e2c3df90c1098e1e7432b873d103d1d462b983810cda1e144218917157e125405b8f9f0aa74ccc3a84539845a0a749a343dd898212944228f9e85e70f741798bb887bb0bcc015867f020647145668b83168e06ec5978489176e2ebc1c084a885eb436484b8b7085e70f745b483dd05e600ac2ca867f020619348e28e5116ae2b0c59e83a503762c941c484891f962d9c2b08f790aa6243c296853921320bd23a0c15916bd0f76179802b07ba122472880e90ef22f5c36281030e811de624486c502061d9c2eb89251096103456085ff16a11d9e5e98ad510862d3a3abc159178512962b9889b10e641c21eec02b094a0bcc2ca867f020618541ee8751966e06ec56a47499ff62cc2252cb3b03761b1456c43dd89820f72179c02b07c2129433f810316ce2da45618b3d1ef21654261890f0aa642648e2852d0a722d5c1d282f28e8b46045614729964e06ec56244a580560f8425246f5967606ec56c4615958206ec59144a580561bd48e286c5094a2d4c3948bd6894b15cc2528b8d15ae2f04261853b07a912962b984a50986210c5a0861507a91d065a9872990862b6238dcb3903762b5a252cac7094a2b02387c09d028d1c2e2ca88cb0f411bd6081867f8d8a00aa326c4c109862bda0e2d3210e36071437a4635845a0a749b746158a762d22303c091028917065a78f7917a5166e333866b16a114fe7508f28893b14fc86240458982130c56a402b805601140df81bd159a1704597424d855209320d6c57f0c0d00ae23b802a809306b40888048844f43a411343b58a2e0ed2206c29d0e1d09f63be827c84e31b14138429587660a521d8c44b1e1d07f61d881fc87d30e8c326400d883e003211fc76f047d07ce3b881f2869f0dcc1a7412b8bc604aa077c03f01dd0bae074801e842b0e7c1ce8c24805701140de8215098612ec0158b2d159647141a58ead078a2e045b78bad05122eaa015c40d042a12ec26184c1008a06f41f4859d0b364714394849d05d62ce459d8b2900562cc2206c2150976130c2608045037a0fa49c591c5081a1cc408186151585103656c83c516750fa65d48b3705d62b52096c7bb07fe04b2122c65d255104b61c8872d025a15843cb867f02d609143854045842a103402283e8894b))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf201dc77d0d3200ec7c886670cfe1df434c8ac3098a3f2201fc00306ee199c33f877d0d3239648e7803f158206e472b8b230d3e16247e59285071e2cfc7708715066e1c8c804403f9cb203a401d8f9106ee436c48b8495101a199c33f8ac3098a02d484e813926960d3c319808303aa0cbc114403b86ee436c48b84950cce19fc1cf8843073245a419280af051e3574196823f0485006e00780030efa16c400d8bb517362d3c5b2866d0b82245c24a9169015e11fc950401b801e16c4001801b17262d0c5ac838102023ab45cf8aad1e8e165c25e8b97172203fc293401b801e16c4088800306ee00fc5a38b5d054e19a41168ead17721a9400d8b83060620fc43a890f22d20c94291889f0f0200ec0e18d27225e208201fc00f00060ddc2d8866721b6243c48b891b21321fbc3f98ead007e2d4c59e83a10d4a04049ca9192807f0ddc86d891b0fe616c43be87d11e0e49ac1e580ff0b5216ac758836106b213fc0fd83ed052243a428b832f05be44fc431400380062e6c5e987750b0e00fc56a81b901522cda01fcb9b03e216c48a78bd516ca161c5a78f0724d60f2c07f85a5047a2e2c1ac852d05a60cd439b870d2662148a001c00301ca2e4c5a38bb7159a19fc1b981b9165e1b54139819916ba0e6c1d98bb90d1a00fc5c140e5800603942cd8ad7098a0a5a166cf9116cd0a5e0018b9d0cfe1a647e440e581ca2d0c564866b016a453c5cf8f9116b2131435640e59f2203920fac1b9167503962c3877501ca2b040dc80a91645039607285870eea07d4054802483eb19ac33f81f501c60a3c29d8e4b0d4a20a457d8e4c83eb161c3ba80a984e60e5c0fa90f903620ecc94c85af0152470486840e58cfe1ef454480e3051e394a001c5b100062e4c5a38bb716ba0dcc153914f073e08b45dc86a500362e0c181803f90ea0cd4148401b8b622d748e283b3176206d42cb82ea800700fc5ce8b430cd616c48a78b9f0b0e3c1c1e580ff03e2169411e8263003645bc001403f807e19742cd866b0b622cf48a78b530b0e3c1c93583cb01fe07c42d2801b16820d642968b4526520cd4169863912461c34253403f8b6200fc5a88b671e0e3ab45c68bd726520cd42dc403f8b62453c2c38f07079603fc0f8801b007e2d145a98b3d168212f4352810111f500fe2d885871e0e0f2c07f81f10036453c2d2823d007e2da45ab85490e6e1464001403f86e616c42c38f07079603fc0f8801b24d60d648a785a5047a0b4c88987750a9247040c18517031211d423984b7005a3a8487493251e521c9404b813f214202bc197803e8037186400d863d01ca027409f403f807e3e7a11ec82915f612d425b84750a2e049c227863d01ca04fa0f8c58701fe0f2c78385b1229e0f148f2914b24aa3b0c0a6807f00fa3b0425984b708e63a8432a86970c3e1a4c8e5829683c31c4c865411f8af20f3a084c52d0c322e5c5ca87351dce13741e7892308ce440c08484b2820304043788b9a82030a8414e8b42807f21ec291400f9766003c01f8101179e047c60f8bd11d120eb41c383c9065e15fc1d381e11712156c84b8b7683c347147a48bc5276a2dda08fc101179e2ecc5a6811f03c22b4a08fc6c5007d040601f83ad24da003a027c3630d3500fe0078bb3007e2f3c2bf810103d22b4c02781e1169a2e645c4839d15a64dd45de92630e26245461587ed053e4eac5b184431789013e569857f173247145e281f117a207845a6804f16c60a7c08f41f1a38a2f141d98ad30afe473c404818103c22d341c9830703462ef40ad92630e2646a486541e190863a22080c03f02023c1c7568bd117122f3c5cc81e125ce24820f0c6ab178a07161e580ff030f060c0c48352823f2e641d0837710fa3b9c2be832f12422ddc84d82bd257a4b82080c03f179e2ecc5a681010b622d8a080c66d17320ddc2bf8785122e12548b480af0cad0386057848c807f2e6400780e10d0e00fc0f48ad305c647948a5869317a21c341958b89255e0b8430e8b63053e056c1ec887510ee426442c86ab05b62f140e58b76807f2e64080811f17a22e643438187171207841e081c5007e2dda0e2ccf30d0e07120f0ccf30d0e07141b6418787660b940da81b301ea06040c380c103c104063dd8bd10d0e04041e08f07171200fc5bb8c390d3500fe15b83cb01fe00fc0bb835310e2060c5e241018f762f441d08e8b166a0dd47838b89255e1cdc1e1887d10ea2f1484c87a30d3e0f2c07f919703060d4a070c775020207a40fa90f923ca163c35d937b01c202a40d8935b1c6904067c88b4d001e02b67568bd1015a2e645b18299045a0dcc01f8f0717124abc39b85231fda21d4835830301fe0402056cb9916c60a6411683730f762f4401f8f0717124abc39b887d0a462f1443a83030d3e0f2c07f87310e4e402c2e2403f81f6181a007cbb3015a12642458ad302a62f347448ad3070e08f44ce82a30a9e2f3c3b7857f022a2f441d78f53212e0f245c48b77065e0e8c1be939f0e2a0adc72b909d121e2454778869f0c6e217442d87b927461cac01f917f059a0c24413886b03e2003a08ac57f0cce17fc08a8b188a9f1efc5e883a7070e3d4c5c493290e6e248c43083ad070e3d4c5c483c9212e0cbc5bb82b7251112667c88bcd17662d3433580ad16c6122c5698153098a02d44218bcf0f7e1ab45e8448b8d8a) (ReplayFast.packedGroup 6 0x2e1c38983350e6e47b429e809d174903261d083770e6a3b9c2cb89210192426c3c2887f0cba1a6c5b940c19dca0302064d263220a141a060c5e51e0e2f2c5c78b3b178614c419a8d0080e316c40658b6717820e7c06585e5079603fc783878b17ae05dc0388143171a030439b81831792074c773401b8006003c42380bf17b616c400d8b25167a2d9c2c080b70cda487448789171232426444c87f1033617945b483a11dce08ec8e28b5703562d7c39b86a70e26156485184e90919006e05f85e5108e2f6c1e58f07019203fc1cf801b16462d4c5a48b41100a1c4c19a8737121e428c84c852d0f461a7c30240c981fe2f5c5a88b8d045a0a6419a887d23262f2443a83030d3e19e430240bf8b1249ac1e580ff1e0e0d6413d81a7019202fc0a6816d25f21e2a041c737170d00962bf802480770b0c277815b0aba038473140259ef205643c1401b8cda3de448b84952552050a001c00f0006006c5da8b93004a2b340dc8b2f17262b341558589223a00645ae83930a222e0c0d380c501aa09041dd8bb9042a08c2012cbb50b622d741cf82a11d5a3c1c5dc82311705006e0078003004a00ec5cd8083173e2b242628f9116b20d343528115173a0e5400d85d5238a2dfc99489250fde1b9c31c85651721006e2c38b9f074e2e6c35284c50e6a3b9c2cb8921124624943c888b322061fb442587ef0cba1b9c16986390e1a2e442d28b950a5a15e428384dd0a061da400d90a906aa09fa041cb9b1592131472c91cf077603a40bb84fb04722cac5ce80b30cce0e0c62c832707ca243c48b88bb101a22643f78f91035a2d641a685590bf6499409c869f00b6020c94285d90e562e5428385d48077009400780031dca2cac7568b9b173e16040c885b116b249ac1e580ff1e0e0d940bb8b7f04c64ca4490909b064e2e742c391130b4a00ec2b2917b0a2e14645c88473096e12f431c86cd0c3e417a01dc52d17362e7c5ac8b7f2652248c8818263074e2e5c3a585970a16042420081c3172100960078003007603bc0128ad517aa06e459b8589003244741c981a716ca1a3c06a851117160cd40c38bc703962de41b882b723260fa443a4187866a21f41a3837110e2061c5bc411f8a4200645b440259f220d3408f85d5238a3ac40ea8b69004a2d5c0d58589223a072c39b850501aa2d540d881b306e20d941e182b316be21e429687ed1d0907567c891c51d62075435281e103e208c619a932912521fcc492884b1246218439b926f06920d1c9a084b1061507868e28589223a072c28280d505be0d0c0d881b303b20d9413a82b3095a150c2308ffc83ab47142908b8f0b1244740e583350a0a03541178b7d036206cc1b8836524de0acc1308bc310f214b43958230823f3e441a6811f16d200942c4911d0726035428881a716ae06ac43e834706e221c45aa818782ee059c0ec411f9f220d341cf811f1dce165c49487f3030e07540f0833503e32b1c0f5c1b9165107861cf8ee712521fcc2cb887d0abe0d1c1ba80e9165213540d841d5873e3b9c49088b30b1244741c980c501aa069c0ad824106c20754197833505be3ae45c2870d0af2432a0eac39f1dce24a43f989232206165c39a887d0abe0d1c07481b102ee21c42838b84830f1a941d981b5036603a427d855f003e0efc19b822b155a03943ba839524fa2b140dc8b26823f3e4429083930a222e3c39c84f90e962b64262834d1f9d03be01d800f0006047c7728b370b022f541e580ff01de061c5e340ef9e0e2e2c19a8737079605dc07f83a11dca2cdc1ba84f910e23b9c2cb82b705722484491878b02862de440c91030fda027405781df0a0e2ea40cd80090a6e03bc3b4411f8076000c00783cb01fe07543e885a90b5613fc0fd852d0c52145c08f812683ab003c2c385a50a5a000c889926b06c60d8478380ff079600ec77285b1023e078444381d506ea07ac5b48b5704762d6c39b85170a32070e25e8639038612da0f5cf0701fe0f2c150919310ea42640c38bcb26522e1a0eacb330a3207520f0c32f1d760b7a0eacb25165a2ca459d84bd0c721cdc3529069038714fc82f411f879605dc935839b06b20d847838ee50b62159431e916b023e2f2c11d8b33170e0a841ba8544823f047c5e18b5f16622e1415083750c9d047e26e811f03862da411a878903a7165c37441c386ea0a840e181d3065e3d120e9c87d07862e3c43a88790e7221743f6830d0ed607bc319809d252d070e1ba82df10fa0f0c5be88771166173208fcb2516522cec99487370b2e3d5205acacf03722cc201dc00f000639648e784fb077649ac01d8ad503722cda01dce59239e13ec1dd823924d603942bf83771f2201dc1a6866721b6245448b891b116a1fbc3f9926500b600ec2ea80b50372395c5928b310d3e0e7c9378713250a11e419783352196203c5938b2902b64b6c1c68292816b0ddc56180b524de056c365832f066a2b1c0ef835d03a5039659c81b915ad02d601d85d503c22b3a01dc6190a8615842b1835f0b55006e2968b9f0aca2e545cb84dd2636047a001c00f0006006c01d8bb50efa1d9c7c88b648077000c3be803b168602a60f58ac8807f3e445ac403b80061df434c867f00762d1c566866903722cbc01f87d11fc500fe2c48b470cd219fc72c8fcb071e2dc42418f9116b900ee001803f00762d4c56081151f22)) (q (ReplayFast.packedGroup 6 0x4b6478382a716c62f445c4849101910456236935f24522c5c11384150229047e2c5877508da48a458b935f082a030c7cd825509be38a208ac0c30f5504261cb925b0005003e2c782e5041a003a076c7350ffe4b8a072c7bb081604b2071c3ff0f7605fc5ff874302d5032e1bb8331048e45b2064c8750c2502ce1bf8c28803717b440e85cc801f3e0407691768007003c00180250036085c16591c50166199407180c9159a2cbc5c18b470162032c5dc87cd2266146435840c9842e02cc33280e30036471416580c9051e1f3489985430a3203947328e73097e1cdc5c040e58d622b1a065c7cd01ca0b52064c2172666211c0658bd68167006c0598bb501922ee48e28b83042e2cbc1d68f9121622d745db93291242426c17a40c982120b2a059c01b042e39448e280c91f220b2c858811f03060eb4404817b022a2cdc0598bbf100a24643f885ed212e2de208ac115164a1bac5ab80b3121e245c1d28737213222643d28559035905ee0748b3917a62e345b3858101664ca41d286a505462c64492865d0b36212c1c382830456083a08fcad5157e2b1c56b8ac30cce16041c186530f09032672880e90596085c7c8810916762f5456c8b6921622f5c1c182a30bf6427434f863901922eb2084c2d50f8a039628c85aa81430a8c00f401b803602845d88baf059619948588177168e2edc1c09333023e2ee2050c01b01ca23c40848665077a09f47c8817b16be02845a4417b8cca0384165815982ee047e2cb87350a0e4414408410991e2032e33293331f222b645a98b690cda0a6c06540e580361f340728109108e0a0456b8bc1167202cc1658177075a165c39f8507117a20642f690a716f50426858933317ad0396478801ba162006c5db8281175e039410b8139165d039600d8baf21622edc1408bb9075e0b543e285510e562cbc1c188110a621c4c48a90a3116a0cbc2e683cd070a2dc200dd0b10502085c08480e515aa2efc59b8bd3059605dc00d8bd501df165c39a91530a0d006e5e98b37177e14c40598f911912006a072d0b1042e042414080e5059605dc08f87df0d32038c147859b1ce103968588217021216a42b78281075a39447c880e902f605645e18b3b01de03920acd16505aa1a7c3958159159e17ec5af41598cce1c4c0ac417b95ae2d9c26282a31fa105663bf89150fda3da419783d082130a0408487c517aa2efc59b8bd30273165c26e85310e261cd41fd82cb121e05dc3fa410982120b2c7c88177023f165c39a811f0afe199c09c85070e2629ac45e4139959e04545af411f8e6a165c5e08b670a0e13f479f41098f8a2f0c59d80e5075a03be0b0909716f903965ea8bd7178615fc33387132606432a070c38307022c8a065c57f17862d4c5b48b3b0e2608b465440c18e6a020a05ac37d07062c9a050c3a70075009636280028037006c5df8b3116922d7c2cd8327070640ba00dc2d50e561f141d7871300361c4c34c90a3100a0cbc48c83cd0fe20e142f687230142421200dcb250afe2cdc591859b0a71006626e84f28007003c001801b1726009456485e5173e030405a91c516fe032c5ce826300322cac05983a50afe2e54402890f122e426444c86a70f46156434f80c9172212fc24340c98e42186200cd1c516fe15fc00c8b5903962db433e855a818317945cf80b501962e742ea8b930afe3e445ac83a725c6248484d80c10e0e2caa060c19721a21cf42a440b78f6e2e5205acb43108e02a2012c01b1726000c0078025165602d44238b9d016e07145a140b78cda02dc5ca85810e263de448a8917116a226439783e70a7a4d4c18740b58036003c00180251656211c5ce85b116b22e5c2f28b9f074e0e0c7738921213620445ca403b80423b9a012cb931dca05ec5a18b9f108e2e741c0866d00762e5c2d88b59074e009201dc57f0b1218642d28b95172214b4389881107ce245448b88b5113200ea012cee516860e0477389212136009200dc003001e006c05a8acd03722cbc2f28bb9108e2edc1bb83a101922ec48e28b83066a099c27a80c10785032602c8bae81830a945ae8019168d02d606480c1016a1c4c931890f122a42643f685e50a420e8402c85d5238a07c419a87370ed21e8c296853d0d3e169439090b8818303242f280e1018217542c4857f21a21864296802f01ca447428281b1238a072c16f822f04c21cac8f682b10e262dca072c0c10baa47141d08f9101ca2b3c5a4884316bd03962bf83770e26498c48d87f301ca230461581ab066a210c5a040e595822b1c5618335064103061d0837700b23b9c0608acf12520e4c00c87f30a222d7c27b8b8481c315fc56c8bc301c21c4c2ea91c5171e0e7419a8c2b054a0a7c08f8b5281c316242bf8ad917861c4c9318915116a432c0ad8e63034e48bc057839316fa2d4c19b866d054a0d3a064c5e50192211c7c88ad716ce03945e0829f0b12434429680e10c322eac2f483e7097e3ed2070c3a10baa1cfc2cb8ee70fce248c5bd9103245e059c283816906ad03264238bd680b30e8402c40c187423b9c490909b24c63de45a4401b8006003c00d8baf108e2edc931890f10ba4264389857b0b622d741cf85e507963c1c5dc817717060cd439b8c2b261a0c32038c3cb01fe0fb427f8f2f03f5006e0078003003601c40e280c10afe49ac1e58f070f160d8c0bb80c91776) (q (ReplayFast.packedGroup 6 0x1664015835b088a4a3c127846d0b1a07042a6928b032605b42b6851f018e10b4089816681231ce4580404f801e013c04886c516561c445c9834b172e2e7c0678b43016e030406d40b79ef2243c783909902e90246027800f016e04241d6809105e62cea048c109016e16542448abf038a00ac5978b330ae6130c9718091119507162ca9155166e175c26681ad924e226c3a44109816e16645958ac9173e163c0d685cf1736042432e86de835b1654564802b172617542b984c30a6a063e46592e2816f063c5958ac9173a2e7c2ba8595074e06b4140853525c6249c44d80b70b3e056c261922f0b1a2e4a0d6cac9020606b45a141b7a11e2d0a0d6c29b03e1063e1c2818f035a00ac08180f916462ce41c08b310952471459441ad875a0a040d6928d036e07145678ad70e2609e407641c599460eb42ca92e31246249c881889b0b3e130c5d792eb22b906de1d68590835b0a041d385951dce248c88181b302ee4574598418f870a166459d8ad917ae0b640c784d3035303e4015418f978615d40c78bb9098611ea0c7cbc30e26423c2c68b53245e37a40ad911081f3163485982370351023e2b58470809f023c007804f018302ac2ca83910d8a03fc06081d100562e5c39a92e31246440c1e581770a0e2e52060c595072216645cd87d70bae249c5ca889b1ff6130407c8b92809f023c00780c1009d05d63558b7e809f02ac1d3802b0aee1b145ce8b93172e00ec1c18ee71686248484d878524d6197402740c1811e003c05583a70b2a1b145ce84850d3e1e9c490909b0e0d02ae3628b9e811f065c6ff92ca80431a7c242400f8042003c5aa402181563ab4010800f015606f4060802b16e22dd45be8b790ae614d439a808e804305d4010417981a231b40bc8047028d028e3dd818e8043003c05583bd037a03040158b7116fa2c9c5ba802125c62dec49480a31d161fcc16f8523167d063e934858b09a21a1437f87250cbe1be20bdc0ff26c905d675680aa804303fc7838b6b19fa1aac0108b3e81831bec593400f8156003c060802b16c22d7c0ba8ead16d105d62c9873502ea179a060c711037a2c92007c00f0155024629a8b32801f3ab404880c102f600ac946800f1d1607845f781bd0e822cdc597808f8d4a1304385400f8b3202441de80c10fae05ec0158547251a07540de81d3001e023c3a5907520f61a9439a869482f70244060817a81f305ac1e940c1812203e474580c1005606f45988b331676164c971873502eb248c8818f67079503e60488599018200ac0de80f916a62cec5e58299036e14d43a58b8f0a8e1ce47ec40f9818206f4015809107963c1c377858f01f2452c35986b924aa079439640c181220e440e7409183e605d41c6818f037a02445dc8b3b17ae1d5c5ea409182ea06f401583bd0b321f4c2ca80db06ee0714048874b251a151c060907a831f07cc0ba908f01a606f459c8b3b166e165479f89212136063c32e92d082eb0ef42cc87d302ea00ac34c81bd1e0e1d2c2a3928d20e641ec0d68bb916a619b45eb41ad80561d340d680da83e70ef42cc87d3073e07cc067820d194600ac0de8b2f16722cec5998ee70b2a14d449089272136226c0c7859f0cba12ec37c864716590836069868925a107ce1de85990fa60e7c0ba802b037a07cc2a3928d01fe3c1c07c81451d6e1b0c42a826f1f3907ce5978b3916762c8c01d8b3282eb1c440de8b3b02ea2c8a0f0c1bd167507560de817b00562ee45a98b3b17aa2f2c1b9866b21f22f0c057852f07b905ee1de859902f5074e2ca8b2f16462cdc2608640839f162c3f280ff039d07462c581cf0fc9071659b8aad165d06b60d6802b1e0e0f2c0bb81c50d3e03e20e2c02b045a0a641b9839f0946248449189251252426c881884b0fe63de413f919317062ec40ea8bae835b00ac0de8b2f1ef2243c84c8f5b1e0e1dea0bac22d05320dcc2ca81bd073e1bec07f92291e0e0f2c58b869f1652128c181801f124a21d4425919304fe07cc17f933d04ca359206dcb3906962f045e48f0707962e343bc817703a502ae0df8ac3035a06fc0e2839f077a3d3c05581750206036c2ea8acd0b262b3c0228ffb119e4264773819915b105d605583bd0b3201240b382f3234a1b0a0b3c0490eea16641ad802b088a171c127846d0a9a064c0f08f630fae4a9c71881d10d8e05d2055c3bd0156173c01585d515b2164c2f389232206452c8f28acf02ce07640bb915c83f713342618bb4838b3d3c0df8599038a040c84784d315ae2b3c566847b00b201143998ad8838b0ef42cc824b15ae2b3c0d781c503e22b54269873300b22b620f8c02b049e0d6c2cc81e11eee1f620f0c02b0b32064c1ef854d093a3f6a0eac2ff2191074e35584fd219107161c7869d0cd2243c48b9099092a175c8b48ad9015e473c72c83f7034605340c941c38ae22f020d7c29f1e4106b60df8ac481cb03440a140e38f0e092204cce1925d210a470840938132024c01640c99d5a1f5a012c025000502b6069848e804b162c01280d307b500965a68025019245542d880ac81571eec071839103b6039435b80aa83574d7c0614187a296479471783ca82ff0ecc17281af02fe050a064c6c501922e620bdc58b02f505fe0c080c281932f340648b4c82f704240b5c0ff025b48a41138b1681933e44064410987221282064cead0212) (ReplayFast.packedGroup 6 0xafc08f403f8212033c01f8f91166e13342ca8b25035a175a01fc4890212044406792cb007e2e6c02285990b461b7a084c109022a1b1455f4115965604260848115041a2b5a08ac109015a2c22084c4890211044e56a840d158104260728ac8819f033c0228b3a81f305ec07c40fda3c210548f0858d08da1b949af84130ada0f5c26f810881f307dc9a280e703a1013e0078ac9173a03f407f8b9702f6013a067c04501520eb41798bd681532e7c022c1cf1d5a02a402292ca8153066405440b58cfe2b541528b4e81530b240228599015202d42ba837d019e423c065802b0baa0eec8e781770e464a342a387150f06243c45d842d0e563b848649005066e2e52067c0451d5a4b2a054cead016a15d40228599049602a40df912d066e246c3f985231586070c39585c7056102a6022824b259602d4054846d225a245445a858d0e2a0eec40480450eee15b413a84db07ae06940ad8e87172902d60228b9d037e396407f8ad6808b3e4414286c5001e02d499981030502164c067908f008a08dc94681870b3e2344469909b0fda03e49cf8bc103f213b45c640f98b260f8c5e940cf816a040c2a980cf0502003c2668593022a06ec13140cf801e02d456b810305020e1c0f98f53158d02d6999800f016a08340d4867302264a342c980cf06fa1c543c189191136167c05b8044819f08340d486730b264a340078bd316a22d9c56b8bc106f208b426681fb1ff6056c46890b3108216341268186816b02d459281bb043502d6362800f046a07c40ea80b5022a185414e80cf051e08640dd84cd165e074c07c846d0d3e18e459693010502164c13142198d3a243c116876f157e06443258ac7238a0a0410c8ace83e3075405a876f26662d3c59b822d032206ec56a8179178e47145c581f121b108d6362871a84371b14561420d9fc2032a0f8c64b121d0796312832883af164c2ca8bca83574714140417b8b161dd49b3846d01f606aa0bcc0cb0df603f40ea81790d8a2db20bcc0fd03aa06f459340fd9d5a0b2436280a309f20942072d1510195028e05186c50196003c07e80e503aa090a056c6fb0195028e36280cb015a05e405182c909f216643e98723251a151c0bd81e520f105ee16485990e464a342a3871520f102b6056817b019502b605181d7059213e406585990fa602b413081f1047e03f40bf824883e307c40de8b9f074e4e1a056c0d30d120ad410d81468147032c8a880a30b6208fa051c0cb22a202b413080a30b2608b40f88191037a2e7c370867483e32cac1068b3a83cb1c5c5e041d7967206f45ce40cb8d8a3e440f28ead0195061e5d781f1176d032e0078187046a03fc7838cfd0196164c0158599251a151c3e9872320f21c540eb8bd71792091c5e04187846a061a0f2cead0056095411a859903ca1674783854706860b7c83b874b200d098e1f18b3884c32d0c0de8b2284ab2e5c0de8b3284a3166478387d704930d0c16f9077201d090e59381bd16d908fe59281bd16b1032e0158b61172e2d2c5e4823f0ba62e1c116866d0532032a0f2c1e503cf03fc99e41e597de00ac0f381bd1722090c64381e50b3e233c84c8f0702e9079e5f7802b16762ccc5968b2b0b2a14cc2cf88cf21323c1c0f34125824a30d41d18c5c83c31cec0f042478a622192121c02b172d00662bd801884831b3c1a6422f8af63c1208dc11b045d08561b88214808b0114001423f80562ec20d4c3890351028e06380a2847b165c8ae4239893a4dda07dc0fb224108de6518002846b0b24007422f86ce19ea113c3710da507ee2b8859303f627da10cc16102c5085e1a88215873a450a107d35d2259083614c83228403130c1f141fb916633d20fcc71703f107ce29a81f283f30ccc9d541f3866608020b1c52f02c507c629785ea83cf06f40f38f5b1675079e0de877b167507962998b9683c3198c35541d58592073a0e9c3810dad073e7c8800e838b0cd43b441c3859e49a2041c08317950706213904082eb05d45cf4045808a07ec566416783ce068a08fc593099a232c97741158aea15dc59c41138aea070a084c12f0f5503e6875869c819f08b414e84eb0d39031e1c882ae809f1dd42c5811f022900ee1c892c2801f003c01d804f0d8a2d62027c03b16aa013c063803b24a6033c0158b5d16c22b0c5b485730c9a14d41ea8b57067609a48c040c7818e1b1402740c78076013c5aa80c700562d745618b61098646040b98b5f08f62d9a067c0b70e89031e1c280f90e89013e01d800f16b100ee01d86c5009e003c5b6403b809e003c01d80c7019e1ca206dc6a90b79033e56281030ce62db484782bb26662dc40fd8b7b08f62dca063c04f0e52013c562800f009e00ec5b68b3f071206a415d93330ce62dec5bc8b730b261a7426683008077013c007803b0e52040c3398b7d158a031c5bc908f0a6a1cd426686a516e215cc38540c78b262db40b9908f0a6a4b8c5b88ca3124e130c6fb403b809e1ca401d804f001e09c45b6403b809e1ca4027800f16da0e240d4867316fa2cfc5bd83a700762dc405bc38901f1013e0278ead009e0eec84b80b6818306ec59c40b7809e003c2cc80b702064b2c72c8105077620248e7838d0eee066498481e7085a07e40c982190246068c94982f104a2443448540b78e66012405b92cb0b3206643ec86c2816f4b2c39983bb0eee)))) (q (q (ReplayFast.packedGroup 6 0x5a606a83bb26661c74090c1e90b22000a085c1cb021603541dd909703d1042e75680d581aa0f2c0c481830006030c32b40d59bfe3e44113826304ce04840f981d503d247141ad8169039607dc0ec819302da03540bc81b508ea042c1b9822d0a460d940cf88750ada0c0c28e819c84cf098c734835b02d207640b680130005098e131838f03d1098e0ae8e69034e08162c68002804b13a401241c786f6064411680b110d6205c2f640ad838e3ab43628f9104ca02b4131800f0d9e1f540b58fe30cd207ea0e3c2650d8a003c3678f91015a081434c800f038d099600180d30cad098e007818684c309442128e2284a302640e0843b084638520e0c43f087a070204cc09925d211042159034804f09442ab8439004d095620a84110a9109462ab82510866106c70a42519c1a109c80a424b9e620fe488a86c08487090c77342498e22000a0b8c4e102e107c61c7832d01c6396413591ce815b02b40ba82a103e102b614e82a702b100867568bad1e0e05ec0108249073e02b45c042498d8a2e4211dc5ab0a1a1692010c6c50b6209241258ead04764714758800316d22d5c2c28fdd0c3214b45ad8639066a1cdc3b58903213200843d1424b9d5a1b3c125877d00061614189424b84a213e42d8824b16cd09462d886cf00062d9c2368fdd02d603fc25984470581093623b80028497161c2a485a4849316c45ac42478e2615ec8f6424389fa08f211fc5850dba48da11bc5bf26d108d62c28f6c82e70a8c14d8172816f02dc00142318a6206f201fc1d7032e05740d0803f03f508be84781e8844f080c783821b840606bc1978003066e06ac15e81e91e56073210cc02f26bd085e5d487c702f5009621a86d11186074a007c00f0049000e0078002842b003c1454067801e019a107c00f189d054e0078152841b003c7774205801e305a101c00f26e90806007933883f7003c5a641f7801e2bf20f9c00f15e907c60078bf483af003c5b141d5801e2c120e9c00f0a81074600784d8839f003c26b41c3801e31820dfc00f192106f60078bbc8377003c64b41af801e2e620d6c00f18ed06ae0078b768353003c5e241a3801e2e220d0c00f17a1065e0078bcc831f003c59a4187801e2f3a0bdc00f174d05e60078aec82eb003c6044173801e306a0b1c00f17d9057e00784ce82bb003c5694159801e30c20a7c00f193504860078b1c823f003c64e4115801e2c2a089c00f189904260078c0e8207150c7ee407fa1a21524236858904ae001c0d880e7162e01fc76181a681fb09d48bd8359115a064a076c4fb239d0396255816481c7162491740df801e211c01240d581aa003c94d40d5801e2c14576829915e9033e0078c4081970dc410b40c5801e11a2060c669069e44f411340ad854208c2055c53123520062054d3070f05028e00782048117106404540a18b2e091a048c7350121013e0078c68808b08b49b7403f845a0282015c7c71a21007e5ec800f803e003c0658045074200ac43a90990042128a015c01f037a013c007802b166616c459281d5164e47143418b2901960ef4291821504c20a8401f8b36809f02b400740458056003c065801f037a011459d8bcb01ca1c4463691c517ae2df40ad8bc3171e1494117402b82f2003e00f81bf077a4b2c0078673005647140ea8ac7158a0cc40278ac302be035c8f28fd315ae056c1178ace809f007c0df83bd2596003c339802b03aa2b148e28ac70662040c0ae824b008a2b640d7822d0a4621d4248830315aa1a7c07e400f9f22007c0df8acf003e06fc56183bd0146092c11681af009e2b5c2ba800f06e2011456c83a1259613742978dd50e32058c58f891505a222d436c80e309de2b3432e83e5050d028e00f81bf159e007c1de92cb072606fc0278ad7001e011456c8dd502c6243c0ad909903461aac06a80c5052a2b1a027c01f037e2b0c00784f9008a2b641de92cb0b3244e41918337035e080c076401f803e16c4027403f81a61a249308143273603d42b3401f801e013c05180a90d8a00fc00f819704aa47141448b7e815305e402740a3809e0114055404f9f22007c0dd8ac3032e003c02286f5007e083c144851504f900fe00f803f0b62013c00f86c5007d013e00f803f019606ec027403f832e1c6c7c8819725960eb493681bb158601140cb86f515aa175c492884b124222cc00792cb075a00fc93f8112807f06ec0818ad10b9a2b3a00fc03f003e028c7c886c5001e011459d8b250efa0a2410781ab1651028e00f814f007e007c96581d517c201145f580a901462f9c8e2828917c502a601f801f03aa2f840228beb0b2a15d45f488a91e7d007e7c8801f007e02dc007837d0152030406783ad041a1df40158281098606cc0ac8bae819f0114106802b03ae1df4232828081830eb4106802b0efa0a041be81b302b22b3a054c20d001e011401581d70efa0a042ba8ad904022ee200fc0ad16b2030406f908f01521654564824b026e0484264822d003e2e4434f846d034248a2060c00f172a02a42ca803f251e17aa01fc0cf0212044401f80c10e36033c084803f018216641f08e68818303045ce82cd016e04440d486730b2a2edc11b84c3057e063a060c1730b9e00ac5c981110ce61654022857309860bcc1d98175124e226c33b859e807f0424067803f01822e745e982cd035202dc0888673046e) (q (ReplayFast.packedGroup 6 0x247a0a4c085029202040f9c50f07fa000a042c44d0a99018e3a78edf00c611348df883b20ba08746f9811d037e021478583391d7d07be00787d91e39020e83b808283c31ef492c40ab815620420d3c1a70351045e313811682bf21b40af41db883218ea0e9c41903a5074620c81d0839f10640e741d988320faa0eac4192311073620c8408811b106404641cb8832125a0e3c4190805070e20c840482bf10640af4017886e005a0e0c4cb002d06fe2198016837710c400b41ad887a005a0d3c537002d067e2158016833b109c00b4191884a005a0c5c423002d0626210801682fb107c00b417b883a005a0b9c41b002d05b621f801682d710ec00b41698c72005a00cc5310031016e1b9805a80473c8c0b6401d803a008a0b3c7c91f5d028e05b80a282c73e440b540b9884a02e20a7c4311cf904be1c2812e828b0e8412141259d620492084c109274904de217801681331f5c3e986cf0131006642780190e2615ec1a288b51db5046e0a2815c822b02d45cd410b81ca105a010c00f004104260b48587004102a62fe919c8123024456840998efa031a039c4630132005a02dc2a510f9009e22f8027002d00863be815d0042031c367805b00e3028c734405b8eea0eb4001804508da162c2d94021804247947a481e880430ecc0da81ff0365005e08a801700e606b40548c7d00e21f0463c802100b501c60398017035a16ac0398017035a01c49b88c7080e3005c03980a918fa49a48e7851903b61a7c0d68e5901d2042463d85a9190601c49338c2d160617ec63c410980e6005c0d680a9229e31f2054c0170152045402d40a9802e01cc6398115165a005c03981ad022204244238c7b0b060e0c0858c751e0e2e0438980a882173c1c5c083a502221e7c0398017035a04545968109108e31ec0858c73100a243c84c87a30d3e0f2c07f84ff0b4a145c07c401782f61b1485883ad022a2cb45d58017121e436484b8b6e802f42c400b8281213203043e28f91175a4b8c5ad4017822a005c1d681b300063f74017851307f901e61d48389115a1c0c2c6846d07fa4d7c8bd81710c1a0cec03c4115816e01cc0d680ed000502ee348839501761eaa076c02f01f903069b8800280e705ec03980ed0bca0302076c073077a045402d819902f607c47378b6e818304540398e5902f60ef402d80ed218607c485d819917522dbc5d58b450182138a08acead00e7046c0bd83bd00b6000c5d680211fba4dc410b811500e5046e5d6817b02361dd407e8002823704545c091c50236152408fcfdd0005046e0a781bb00b206fa08ac17b0e6e0cd45d5800317463f74296824681fb43442c4811508da03f403f411588da24d403f410998f2008458140f7831e06ac0b081bc80e701cc5c040e788d639d205dcf6d01b2092a03ec07d01760c547c8911e817702ec318862f0c564b92011c023071e073435d8166817702ec18a8f9101ed02ee109831503de05dc19780e70422118c084811f021202ec18a81151ca2082474c41158d9e08ea084c0bb0426084423180e702120084868898b00b5042618a92a70d9e06ec18a81c302ee0cbc0f78739061a008408a815310c221e43bb83b9026e03140d6839d05560a441e1810906de035408d861c826f01f41e38e510622448a05dc1370426084423180e7062a07bc0bb832f017632646318739061a217448181971402327c64c8c630e723da464940bb826e084c108846301ce01f418a913f03de05dc19781730d7e458c37b86f30376070c06387bb0f86197439c81ad061a217c84d9349243a46342b78163245e02ea0b9c137062a4a9a08fc11f037504de109821108c6039c18a81ef02ee0cbc5d28b8103c22eb208fc1c303c2047a073c2130422026206ac0d5026204cc7e740d59c0a04dc70f40cb8b12398c0d38f3700de039a003c00303d20734127801d08da0764022800726aa12ca063c19701aa04440c3800322aa06bc06580c7045e080c0d081fb06e60a9443e80450351032e0019155035e044406582a5045e07ea065c00322aa06bc0d581a30d0a05cc0c786930e1a4d3c0654173800645540dc81ae81ab03540c34099813209440e082611c2505b60788f1282d3161c007412f86820bb2090c22304520c5c92f41139e6e3cca085d14918f903e68f080028177044c38a814e808b000c00b80b7008a02ec22287751d3608342db40bb802e02dc022816906861634113810b0a9a08e46b880bb09be03e40d7851b26e6033c7d440f988da083c07c812f024105a62368017016e042c0228f630316153411c8709041e03e4342812182960b0207cc7d3041a3d8200bd1c50006005c07c837d02420eb43b7810b1f22075c0de8dd5121e068c72882b707461bb40c78191038e192c0fd822b070e4e9a097c6810dc604ba07cc0450355005e0c7810b022201140c881e9030e3e448e28e51075a0e2c3ba80030356075c0d180e90b1603e400b837b04020adc05d8197034215a415186a50ee208ac0be41219cd2042e06a818702ba042c37d80028217057436281af01fe3d8c02281ab031e068c19882b71df206f206ac00f02b9011606a80450216003c1dd81208217011408584c701a901160b4810b02da02dc0c481871f22460c0b9818f032e160c0fd81bd01621c4c022418982da1b140ae416d81aa0eec0b681799d5a05720b6c1110241) (ReplayFast.packedGroup 6 0x11b42c285b301061d2c6b340238006068423682cb0b0a040c017849e8023045405a8ac905522d0a007c2a9055605d2006c0cf032e0a8c0ac4009801206b409b8dfa801337f400b8fb48003000478880251be600240d68004801300240128df30002017402f8edf1de6003403e8f08801b00946f9805f1de60184786863100ba3b7c0008f110ec61d7478c91571e3500260128df300023c440048f13001a3c6c3ae87551e123c64011800f1e1611240028f0d063e22544008010801f000c23b802300023c440068f1b0eaa3c643ae8f09004a37cc01b80050052044400792310ff621b40e886cf0e460d040f740298046057401281331be5008e0118f0d000600946f980091e261124785803700023c440068f1b0eba3c2423b821301163bcc3fc87f70c36442485581d900d246fc2748edf05f23afc0a6810326a9008e0008f11001a3c6c0128df308020c7c0018895100211741fa80011e22003478d87551e323c743ae8f09005200946f9808b011a00cc0888ebf09720b9c7178528801b00946f9800d1e1a00a4011400d80123c4c3108029004a37cc0008f110102112478580370232022c78c87fd0bea1bfc462808903a613a417e800d0e4a3afc500858707220b9c56f938f2422087c32c831a8013000478887591e3600c4316875f1e321bfc0128df30102000c0048f0b0c02082c1fa800d08de1c7c129921114021d1a018c0010c6601cc012c031004a115c78980011e223a3401c8edf006200942258f0d08ae3c4c00280011e2201f40018ef308ee01b402a875f1e3a3c643ac8f1b06323eaa01cc031004a112c78684571e26012c00280011e2201ac3af8f1d1e321d6478d86711fbe3c5423b86db042900960148005006200047888f0b007211447898f1d0eca178c3af87591e123c6478d82111de618440128ebf05ce19bc78a847d0db6076c0af88e280730004018845b00523c4404e92b70c8a3c243ae876300063c6c78c8f1d0972040c006403180023c440188f0d03160012018c00500023c4409b816b1e163b8c78940298052000408f4029800208c4788402380c2001409981c323720232006c6ff001a4432008c01102660572008c111001e48c4391803305ce3afa006c0210e49002601b85e31846000c3fc847700c500060008df3010a0044789800500121b6c78a800d004e48f471d80311e1a01843078148801b00140008df300223c4c0048023010a111c2578f0b1cf2093441b4009800237cc042800500223c4c0048e79023a019c78684471e1600dc0e788af1002204a004c0011be6021400280111e260024786844702823c2c01b800308ee04aa004c0291c76002477980011be600e4042800500223c4c200860f00c2009c91e8f150bbe076c07588df001a3c5a014c0091de600046f98039000a02140088f13025200c40a78f0b088e3c3430780611db248c478b87f7001b0a34104918502420c540e6831d1e3500260008df3000a02140088f130c22017c0048e3b025200c416e92311e161fec82e844710da239478681d103b63b6424085e112123c5c78a8f191e36194408b4009800237cc02f80111e261844042800500123c342238f0b0bc600dc0ed88e520ba021a004c001002237cc02f8f130c2202142008027247a3c542ef81db0fba237a000c085000a00447898455089e3c2c78685e30c1e00240ed88e111be44248c28000801302140208543001201bc2278f0d08aa3c2c01c800500223c4c04080230db63c7478a85a1013a026c10884b91de6003471d80a5005a00a478d85011dbe055470040298b7612b42e18028801b003401e403980223c4c04280f108aa3c2c2f1844f1e1a01042a18f09000a08843ad87611e3a3c6c78c80f321a63b7c01c8f1681e30044114405581e20852020c0551e1602140208f0d089e37cc01b80111e26001408d88e12212041a0a0c60b095e3c5a08dc11b00823c340088f1300aa3c2c2f18005010a12bc0788f170c16076a08dc08500823c342278df3000a39e408e811a808301042a3400183960004083c24d22e9010602a80110802009c7858005010a3c4c27c809d012a026c0ae8141020e2234884803d1c760294020802c820f183c0e3404189c202140088f130c1e10042f18081111a224c88488e503b61b3c01186db098a054c78a917500823afc0a6852b058a43fc3e7878f020d0506489815c80ab021400884550452021422a8df3088e3c3403080111e26183c2a384f9039a224417b816d0282088c146820902420be418a833d1dbe47c475f805502e214aa0a0cdf3000a39e408e815d00ce050436d923d1e2905b604284551be6111c786806100223c4c30784f9039a223c436800501e2065c37981cf247a04a471d408580223c4c0428df302da0012042c0111e2600140dd81911e163c3489b83ef1e321d4c78d401180223c340428df308b200140b982c71e15021600280111e1a01840ce84531e1600dc04285ad049a07544448801011505260e588951002021e0999230810b0044786819d08a63c2c01b80610266021c9184063a2120752008c0050e9e3b7c2268085029207cc1098ef303ee190c0088f1b00d220e417b83050c3637cc0df80631e1639e419c82d70d6a3afa008c1491be6113456e8011000a06fc9218f0a83ef05246f98623089a231c78581bf000907ce040821f03e6))) (q (ReplayFast.packedGroup 6 0x7412f8006801b08342a380290462185a004c0c3028d001679480018be617dc025803d000a00043219003003e089a002c5f300aa0024000803d0bea190c0cb803502ba001400683af0f7e425c10680411f9900360ae821b001e3e9a002c03502ba00140048001007a190c00b87bf094a086c0068fa6802f00f42f986430c8a03141c381e30472005c7e24041855207ea01ac6430d8a032200bc1970546075a004c5f700ba17cc2fa86430f9e1f5c1c586c100050016322854c800300242fc803d043a17dc02180050002084c2f985f50c8a170c2ee805b00be005c70d8e170c7e139c4179131049a0fc200bc05b006a005c7c790530c7e209c85591f320aa12bc75480650ee60be430d9059208e010202dc035203e38247c2863f104e20bc855905d23e6408425780bd1d4d00d601a901b1c12067c8084035806a005c0c49032806b38440bd8e16801317dc2f986450012158c00190e10a9900262fb85f31eda000a000c213043a00f42fc85f70be617d432186450bba00047da8fcd00123f147ba8dfd00b61d3c7758fc91f6a072401c80611f9e1bf430d803500d2198406d406184aa2b7202fce1d002e415a02dcdfd03123eea01ec03d0c8600e201ec6450382016c01e405d8be6012a02dc5f300ab17dc025c2350005010e002909500863822020c041205a416c0df8e248083010481281ad1c1d010609b80171c4100fe783815c80673c1c0f440298e4603dc0b78ed4804300841dd802900724ccc2f786a3044e06bc022872b0352172c0de402980061b3c014801b0066031401ec0ad02b900ce00186cf005211b41dd87770b0a0ff408f8e591f8201040c94029808a16142368777093e473a010c7770006061c2c28ead15ae03f48418b3903722e7200dc033003606a4001908f031e0eb40d981770052307c0b381a1030e03bc0de401b8d8a00cc0fd80b7006606f40ae81a9031e02c400d81ab0042061c1d681b302ee00a40779333004500ce00193710f9a0b2c014c039005202b40018029035211b401c80330eea162c13681a10b2e0eb47c881d7036a20247e086a501d2041401686af007d00ce01481a9075a425c0c380b7031e06ac86c8915116a17340de40299f2200a400185852106008c9b890b10b4a02dc0bb8039027a1b142cb8e51047e197432d81ed046e1d1c8f081270066111c89480af007a2ce45a880b316cd00f62cb80e1007a2c940778b5e807b30a4352874d1bb500a6858813d000642c40148585210616940258549006716142d2803307fa055401e819280971b1400190b10052161484180230b4a02dc0bb802f006601540019371005e015c1b583870b0a420c52085a704ba103c06c80a50936478409184070412081c0418d4d1b66369413b8dc901723642014c003075608cc02580290b4d012e001846d0b0a012c1d685b28097012c0014055957e2b5c0778ace80970ea485885850b4a06040ca83fd0083152401ec58507ea13948948f6d0b86174492040398006065c01c80230c0600e4011803d166e45f47568ad4807b2e6c01c8197004607c45bc833703322f4c001908f1f222d945df839f02022c7a01cc03915aa065c001803d173645f459b908f002201045e3810301d90106001908f169e065c191805b16f20cd42aa8b8a807b065c0208b8b238a00f2020c197016e42c45e98e51166e000c2c283a50e6e0104081802f177e201448790990f461a7c2d280e523c101060cb803da1622f4c01e8bc680732efc01c8197000601045bc8f4917161cdc1c28fdd0a5a42c45e980b7166e1c4c851832f1f19010601c80b7166e2efc0b08003032e3f7401c90b117a602dc59b90d912321fc42c183830b0a066c05780308073065c00193710f3e1f443ba8f9101fe00e40d8403d977e02dc09c8b368067161458b812d088e3db2012c24115aa1a3c5cd402380462e7c0198bd706ee00dc1d9802515b2000c0dc81b3238a202459d818117960f5c7e9815b01562f0a01bc037021e2e3c0118b9f004a2b645b4829f073a06840018041066a00f401581f4807b008c5cf8bd706ee0f0c43b909b0079010601180030342161418980338342000c0118b9f004a2b643ba8032807b498c5e14039a4520ff47ee90e9101500de0118b9f004a2b640d08003036a0d94019c1b901fa2cea012c02501fe008c5cf81b507660cd45c7402580462e7c1328b5306e6068400193711f222da414c919301fe3c1c5c788790fda21dc420802517aa1f440198169013a15945e18bcb03f24eac5be870d0212091409f4033804606840019371004a1f445cf826516a60dcc7c88b690532464c43c87ed0b0a1694296876d0e1a2f0c38b8b7d02c60422012c0250342000c9b887c717ae3e445b48023173e09945a98299073e0344066850916762e3c2c18335006500960a1814701ea00940118b9f066a2e3c04b8294804b068400193710f8e2f5c0128b7d04922cec2c18f9116d209945a98023173e0a641cf803398ae2f0a012c1a100064dc43e38bd71f222da40118b9f04ca2d4c14c839f066e2c7c5e1402380460092018d1271f3646740a340298d9244ac8f040259ca2043c0d082cb004a060400185db17aa2da405b8b3b21622f5c2c18e5103263f742a481a1000616141fa8bc3224e1c4c05780d90c6a2d4a012c02316d2068400185db17aa1b1456c82a3075a) (q (ReplayFast.packedGroup 6 0x3e440048105001a00d200cc03d0041005e0088071000200c4007800508da005c12c90c6802f006c0008017003e009c03880050e0a39dc3a385c900c5004e00d80010052020c01940118036009c02a400580ea000a000c025000a05a400080131f8e006c001801100fe0082009c01b000200940b480050006418400b8fc7003a004400c88a30d22004c70c40018002000a00dc01b008a000a01cc04d00e100060008050804f1ddc3ba801680130024013400180120002012c0090071007600e80090049004600e8009002100160e08004806b03540024033803a1752017c0a7000900b600e80dc803304c4002401780121f42002c00300560074567801d001211b400b83bd006200640178549000a017c03891c102ca45ec02691e10116473c04087d1238a02ec104804900da01bc23580a900d50066004801d000e01045688017077a3e44012801902ee0514011804f0041006600e8abf06ea0ef48e782ad00461a8443e4017803a00cc564801b0012007456a802b008200bc0b48081006a006403c800900820cfc00b8f49003a1b2c01d4019808206140c685170a32144c3068019005a007401a84f1007e1b2c028803a807f002419f83a9070a0af40fe805301ce023c41e80728077007457c872302de3b5a019c03f007600cc0114045808a0b2a019c03300b1011603a802f006211b48e0802a807f00ec00e82cb1ca201dc05b83ad0f3e00c4236802b007e0da402b802f00ba1d2c048913f1a1204bc365403fa38216ca01dc01d159100de004806680530184004c02900f6471401d8009006e2dfa01dc03b238a021201dc03f007600240f5403f800e000a01dc01d00122b1c8e28069004600740328ac9003a016c8e283b3036605dc1408145008d0026004803780760202004c045007e0cd417c805b000600ac025852d006e1cdc00481b91662091c59c40098006002403e4085800600ac03dc0090a91011600e803f066a0be402d800315ae00ac025852d006e1cdc1238ace807f002404c805b173a000c5ca803f1242426c402934d036e2caa01fc03f001200bc17c80370e6e0e94001802b00621e8c34f804501f100fe01f926680270074009406b85962c840438224808f00745674027825a2c5c223808c8027044c04f400d813602540164005801a02dc0178205008a011c00987d10296009c00280f8808b145c03d40138776004c1da91cf00d6009c0228183228901be0448093010901a604b803f00d101360a88adb1be20134021404780de011c49f8eed036102662a480288013000c004802a80c700c40314097807e1af49b1406388da07748f0405180b200148f04045840a00bc031804500a2124c92185c30c11024e0b981bb1f7d02360188f6c810b02147e340018c460002045c61f000102267da8fb903223eca03dc1b1082601ea043c2e9036502167dd817d1f6901ee03d810a81071cd4011401980624372003c019000d0026004800681030304003407f83c2001a03cc079000d01f6076800680eb040c0034073a1c2001a038c3fd000d01be065800680db08fc003406b83e2001a034c10d000d019e189800680cb1d4400340638bd2001a030c565000d017e2da800680bb1864003405b908e001a02cd371000d01564168006809f453c003404ba0fa001a022ce63000d010e89480068083150c003403f8f82001a01ec7bd000d00ee3e68006806b1f2c00340338f8a001a018c585000d00ae7ee8006803b1e2c00e80030052115422780070b0a449c09d8b16803b001c0018585005200ac00e80308057000c0158029000e16141d88b17027600c2015c00700061614015912708da04ec25a8075162d00ae00180070b0a00748934029823e001a00fc0070b0a1a2c1f9400f8b52001a006d081000d00060008648800f0114006801f0e96013c0078099000e152c0d3907a800f001c0f3815c803f05e4003c00f003e0444003401f801e01c200ec58508da03ec30c8219018500662c280ed0c3201fa00bc001002e07943244017800243c2009c00105f5003e022801a801b00340cb80ad02ba028c01991c5003500360098017001e1df48e2800c80273d240094017816e004e7838006801f00fc0c3811107c2001a004c5430a5a006c001907d0046003c00c801d0026002400b8b308013000c83e8023003e2e547af89290fe63e440048b5f170a0cd4291870f01a62d2200fc00320fa008c7c88009024a3b9c49089231252426c88187f3100a08f45ce8b67171a05dc19a81b30a460d641b18ded16a10076001907d00362eec05f8b33172e2f243898805122a00243f68b870106071200cc0df001d00261d982e502fe06cc07a818101260022007c00320fa150c00d85d50032000c01587c70076003a00cc023003a006c2ea87350b2e007c5ce801902b600a4487909911761e9411e839b25d500a66ea880516da038c595401f80361754001805915ae06e403f8b38803b006c0018b95159e06e403f8b30801f000c83e852d108e008c27c801b001e2e545e08b7316620e849c3400f89f2006c26e8017001e2db45ce83b70269003e02c800e802f13e400d8b3900b22caa009c0d10e1d003e0508b7a800f001c0d5800f03d2000c009858d08da0a5406b825711d60692007c6cf018e06bc7c8815d03ae0a7c0de93b70345001e0078033000d003e001908f0026) (ReplayFast.packedGroup 2 0x1801b0062001c2368001000a00cc008802b001e01c401c852d003200dc01180130b2e00347e0815707360024348800b011a1c3412d908703be0cbc1774009801a00540188017001e0064009802b00023e440048105000e00b401a802f008500360188017001e0064009802b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38697 : (runProg 6 (evenMask 217) (s38697,get4 s38697 0) p38697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h88 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7710 u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z970 84),Z4356,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,Z5439,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z6823 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3632,Z7844,(R u65 Z130 65)⟩,⟨Z1171,(R Z4595 u106 106),Z1171,Z1171⟩,⟨Z1940,Z5723,Z1940,Z1940⟩,⟨Z2772,(R Z7087 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z336 103),Z3854,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z4848,Z1370,Z1370⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z7497,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4078 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1509 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z6536,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),Z7581,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R Z7744 u104 104),(R u65 Z27 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4420,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1822,Z5521,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3674,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,Z4679,Z1210,Z1210⟩,⟨(R Z1972 u104 104),Z5788,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2791,Z7121,Z2791,Z2791⟩⟩,⟨⟨(R u16 Z362 16),Z3882,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1406,Z4900,Z1406,Z1406⟩,⟨Z2235,Z6364,Z2235,Z2235⟩,⟨(R Z2994 u124 124),Z7513,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z717,(R (R Z4103 u12 12) u76 76),Z717,Z717⟩,⟨(R u29 Z1557 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2473,Z6588,Z2473,Z2473⟩,⟨(R Z3232 u64 64),Z7625,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7776,(R u1 Z44 1)⟩,⟨Z1107,Z4512,Z1107,Z1107⟩,⟨Z1838,Z5577,Z1838,Z1838⟩,⟨Z2666,(R Z6963 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z276,Z3722,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,Z6004,Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z7206,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4002,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u84 Z1450 84),(R (R Z4954 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2264 u12 12),(R Z6420 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3042,Z7535,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4143,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2507 113),(R Z6652 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3298,(R Z7657 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R Z7807 u64 64) u104 104),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z4547,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z5667,Z1868,Z1868⟩,⟨Z2738,(R Z7013 u104 104),Z2738,Z2738⟩⟩,⟨⟨Z296,Z3794,Z296,Z296⟩,⟨Z1343,Z4766,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6092,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z7310,Z2859,Z2859⟩⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z6480 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3067 60),(R Z7551 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u84 Z921 84),Z4187,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5116,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6708 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7680 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7724,(R u1 Z12 1)⟩,⟨Z988,Z4366,Z988,Z988⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨Z2575,(R Z6840 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z164 u20 20),Z3641,(R Z7851 u64 64),(R Z164 u20 20)⟩,⟨Z1190,Z4604,Z1190,Z1190⟩,⟨Z1947,Z5743,Z1947,Z1947⟩,⟨Z2776,Z7092,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z4857,Z1382,Z1382⟩,⟨Z2213,Z6228,Z2213,Z2213⟩,⟨(R u113 Z2939 113),(R Z7501 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4083 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1529 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6548,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3195,(R Z7597 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7749,(R u65 Z31 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4442 u106 106),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6872,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1217,Z4695,Z1217,Z1217⟩,⟨(R u103 Z2015 103),Z5856,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2809,(R Z7145 u104 104),Z2809,Z2809⟩⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,⟨Z1410,(R (R Z4909 u12 12) u76 76),Z1410,Z1410⟩,⟨(R Z2240 u111 111),(R Z6372 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7522,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4108 u12 12) u76 76),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6604 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3242,(R Z7636 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7781 u64 64),(R u65 Z64 65)⟩,⟨Z1117,Z4520,Z1117,Z1117⟩,⟨Z1847,(R Z5601 u106 106),Z1847,Z1847⟩,⟨(R Z2675 u124 124),(R Z6976 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨Z1307,(R (R Z4740 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2048,Z6020,Z2048,Z2048⟩,⟨(R u103 Z2832 103),(R (R Z7230 u88 88) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,⟨(R u29 Z1470 29),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6436,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3047 u124 124),(R Z7539 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4151,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5045 u12 12) u76 76),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3305,(R (R Z7662 u88 88) u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3586,(R Z7813 u104 104),(R u1 Z102 1)⟩,⟨Z1149,Z4554,Z1149,Z1149⟩,⟨(R u45 Z1879 45),Z5693,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2749,Z7024,Z2749,Z2749⟩⟩,⟨⟨Z300,Z3803,Z300,Z300⟩,⟨Z1352,Z4803,Z1352,Z1352⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨(R Z2866 u64 64),Z7326,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z502,(R (R Z4049 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1495 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7555,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4318,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1733,Z5144,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6724,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7685 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7733 u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z1023 84),Z4380,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1798 103),Z5469,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),(R Z6848 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3647,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1196 u88 88),Z4619,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,(R Z5769 u106 106),Z1956,Z1956⟩,⟨Z2780,Z7105,Z2780,Z2780⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1389,Z4872,Z1389,Z1389⟩,⟨Z2218,Z6252,Z2218,Z2218⟩,⟨Z2953,(R Z7505 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4088 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2381 u106 106),Z6564,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3199,(R Z7606 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7767 u64 64),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4470,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6894,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z3707,Z261,Z261⟩,⟨(R Z1224 u20 20),Z4707,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5968,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2815,Z7154,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z370 16),Z3978,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1414,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1414,Z1414⟩,⟨(R u60 Z2245 60),Z6388,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3003 60),Z7526,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z4118 u12 12) u76 76),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1590 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),(R Z6620 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3258 u111 111),(R (R Z7642 u64 64) u88 88),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7797 u104 104),(R u65 Z68 65)⟩,⟨Z1127,Z4531,Z1127,Z1127⟩,⟨Z1854,Z5621,Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z6980 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,⟨Z1321,(R (R Z4745 u12 12) u76 76),Z1321,Z1321⟩,⟨(R Z2052 u39 39),(R Z6056 u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2841,(R Z7265 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R Z4023 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1475 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),(R Z6452 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,(R Z7543 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4163 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5050 u12 12) u76 76),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6681,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3312 u124 124),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7825,(R u65 Z116 65)⟩,⟨Z1155,Z4568,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5708,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z7030 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3821,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1356,Z4811,Z1356,Z1356⟩,⟨Z2158,Z6148,Z2158,Z2158⟩,⟨Z2877,Z7390,Z2877,Z2877⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4062 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1501 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6508,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7565 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z953,Z4330,Z953,Z953⟩,⟨Z1737,Z5420,Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6773,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,(R Z7689 u104 104),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7740 u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),Z4402,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z6857 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z3654,Z180,Z180⟩,⟨Z1203,(R Z4659 u106 106),Z1203,Z1203⟩,⟨Z1968,Z5775,Z1968,Z1968⟩,⟨Z2784,(R Z7112 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z358 16),Z3878,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1396,Z4890,Z1396,Z1396⟩,⟨Z2225,(R Z6292 u64 64),Z2225,Z2225⟩,⟨Z2965,(R Z7509 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4098 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1552,(R (R Z5007 u12 12) u76 76),Z1552,Z1552⟩,⟨Z2435,Z6573,Z2435,Z2435⟩,⟨Z3207,Z7615,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R Z7772 u104 104),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z4492,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5557,Z1834,Z1834⟩,⟨(R u60 Z2645 60),(R Z6924 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z269,Z3715,Z269,Z269⟩,⟨(R u29 Z1266 29),Z4719,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5988,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2819 103),Z7160,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z376,Z3992,Z376,Z376⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4919 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2253,(R Z6404 u88 88),Z2253,Z2253⟩,⟨(R u60 Z3009 60),(R Z7530 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4132,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1594 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z6636,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3263 u111 111),(R Z7646 u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7801 u104 104),Z88⟩,⟨Z1140,Z4538,Z1140,Z1140⟩,⟨Z1864,Z5653,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R Z7009 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z3767,Z292,Z292⟩,⟨Z1329,(R (R Z4750 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2056,(R Z6072 u104 104),Z2056,Z2056⟩,⟨Z2850,Z7281,Z2850,Z2850⟩⟩,⟨⟨(R Z455 u77 77),Z4034,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1484 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R Z6468 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3060 60),Z7547,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4175,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5097,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6692,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3316 u124 124),(R Z7671 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7831 u64 64),(R u65 Z126 65)⟩,⟨Z1161,Z4583,Z1161,Z1161⟩,⟨Z1925,Z5713,Z1925,Z1925⟩,⟨Z2764,(R Z7083 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3827,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1360,(R Z4831 u106 106),Z1360,Z1360⟩,⟨Z2189,Z6180,Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u104 104),Z7492,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4070 u12 12) u76 76),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1505 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6524,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7572 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4347,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u106 106),Z5432,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z7705 u104 104),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3370,(R (R Z7711 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z972 84),Z4362,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1786 u39 39),Z5441,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R Z6826 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z141,Z3633,Z7846,Z141⟩,⟨Z1172,(R Z4596 u106 106),Z1172,Z1172⟩,⟨Z1943,(R Z5736 u106 106),Z1943,Z1943⟩,⟨Z2773,Z7088,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z4849,Z1375,Z1375⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z7498,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4079 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1510 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R Z6537 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),Z7586,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R Z7745 u104 104),(R u65 Z28 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4426,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1823,Z5522,Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z6863,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z218,Z3675,Z218,Z218⟩,⟨Z1211,Z4687,Z1211,Z1211⟩,⟨(R Z1973 u104 104),(R Z5800 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2794,Z7122,Z2794,Z2794⟩⟩,⟨⟨Z363,Z3883,Z363,Z363⟩,⟨Z1407,(R (R Z4906 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2236 u111 111),Z6368,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7514 u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4104 u12 12) u76 76),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6592,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨(R Z3233 u64 64),(R Z7626 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7777,(R u1 Z45 1)⟩,⟨Z1108,Z4515,Z1108,Z1108⟩,⟨Z1839,Z5580,Z1839,Z1839⟩,⟨(R u84 Z2667 84),(R Z6972 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z277,Z3726,Z277,Z277⟩,⟨(R u93 Z1292 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z6008,Z2045,Z2045⟩,⟨(R u103 Z2827 103),(R Z7207 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4006,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4955 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2273,Z6424,Z2273,Z2273⟩,⟨Z3043,Z7536,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z4146,(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R Z1628 u64 64),(R (R (R Z5041 u12 12) u76 76) u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3299,(R Z7658 u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R Z7809 u104 104),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),Z4548,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1869 u104 104),Z5668,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2742,(R Z7014 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z297,Z3795,Z297,Z297⟩,⟨Z1347,Z4799,Z1347,Z1347⟩,⟨(R u109 Z2128 109),(R Z6100 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2862 u64 64),Z7311,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z480 u12 12),Z4046,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z6484 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3068 60),Z7552,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4188,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5127,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6712 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,(R (R Z7681 u64 64) u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,Z7725,(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),Z4368,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u39 39),Z5460,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6841,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3642,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1191,Z4608,Z1191,Z1191⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨Z2777,Z7093,Z2777,Z2777⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3866,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1383,Z4863,Z1383,Z1383⟩,⟨Z2214,Z6240,Z2214,Z2214⟩,⟨Z2942,(R Z7502 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4084 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1530 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3196,Z7598,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7750,(R u65 Z32 65)⟩,⟨Z1042,(R Z4444 u106 106),Z1042,Z1042⟩,⟨Z1827,Z5531,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6876,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1221,Z4696,Z1221,Z1221⟩,⟨(R u103 Z2016 103),Z5859,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),(R Z7146 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z3974 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1411,(R (R Z4910 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2241 u111 111),Z6376,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2999,(R Z7523 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4114 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1581 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z6608 u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3244,(R Z7637 u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7784,(R u65 Z65 65)⟩,⟨Z1118,(R Z4526 u106 106),Z1118,Z1118⟩,⟨Z1848,Z5606,Z1848,Z1848⟩,⟨Z2681,(R Z6977 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z285,Z3737,Z285,Z285⟩,⟨Z1309,(R (R Z4741 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2049,Z6024,Z2049,Z2049⟩,⟨(R u103 Z2833 103),(R Z7235 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6440,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R Z7540 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4152,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5046 u12 12) u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3306,(R (R Z7663 u88 88) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R Z7815 u104 104),(R u1 Z103 1)⟩,⟨Z1152,Z4556,Z1152,Z1152⟩,⟨(R u45 Z1880 45),Z5694,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2750,Z7025,Z2750,Z2750⟩⟩,⟨⟨(R Z321 u15 15),Z3811,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1353,Z4804,Z1353,Z1353⟩,⟨Z2152,Z6136,Z2152,Z2152⟩,⟨Z2867,(R (R Z7335 u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4050 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7556 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z926,Z4322,Z926,Z926⟩,⟨Z1734,Z5147,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6741,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,(R (R Z7686 u64 64) u88 88),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z7734,(R u65 Z20 65)⟩,⟨(R u84 Z1024 84),Z4382,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1808 103),Z5471,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),Z6849,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z174,Z3649,Z174,Z174⟩,⟨(R Z1197 u88 88),(R Z4651 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,(R Z5770 u106 106),Z1957,Z1957⟩,⟨Z2781,(R Z7106 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1390,Z4874,Z1390,Z1390⟩,⟨Z2219,Z6272,Z2219,Z2219⟩,⟨(R u60 Z2958 60),(R Z7506 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6565 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3202,(R Z7609 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7769 u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4475,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨Z2628,(R Z6905 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z262,Z3708,Z262,Z262⟩,⟨(R Z1226 u20 20),Z4714,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5976,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u103 Z2816 103),Z7155,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z371 16),Z3979,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 Z1417 60),(R (R Z4915 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2247,Z6392,Z2247,Z2247⟩,⟨(R u60 Z3004 60),Z7527,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R Z4119 u12 12) u76 76),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5024 u12 12) u76 76),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2493 49),(R Z6624 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3259,(R Z7643 u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3548,(R Z7798 u104 104),(R u65 Z69 65)⟩,⟨Z1128,Z4534,Z1128,Z1128⟩,⟨Z1858,Z5623,Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨Z1322,(R (R Z4746 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2053 u39 39),Z6060,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2844,(R Z7267 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R Z6456 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3054 60),(R Z7544 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4164 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5052 u12 12) u76 76),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6683,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3313 u124 124),(R Z7667 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7826 u64 64),(R u65 Z117 65)⟩,⟨Z1157,Z4570,Z1157,Z1157⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5710 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2758,(R Z7036 u64 64),Z2758,Z2758⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3823,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1357,Z4815,Z1357,Z1357⟩,⟨Z2159,Z6160,Z2159,Z2159⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7489 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4063 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1502 29),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7566 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z954,Z4331,Z954,Z954⟩,⟨Z1750,Z5421,Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R Z6794 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,Z7690,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7741 u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),Z4406,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z6858 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3656,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1204,(R Z4667 u106 106),Z1204,Z1204⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨Z2785,(R Z7115 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨Z1401,Z4894,Z1401,Z1401⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z2979,(R Z7510 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z696,(R (R Z4099 u12 12) u76 76),Z696,Z696⟩,⟨Z1553,(R (R Z5008 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u16 Z2444 16),Z6576,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3208,Z7616,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R Z7773 u104 104),(R u1 Z41 1)⟩,⟨Z1091,Z4494,Z1091,Z1091⟩,⟨Z1835,(R Z5568 u106 106),Z1835,Z1835⟩,⟨(R Z2651 u20 20),(R Z6947 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z270,Z3716,Z270,Z270⟩,⟨Z1278,Z4730,Z1278,Z1278⟩,⟨Z2041,Z5992,Z2041,Z2041⟩,⟨Z2820,Z7165,Z2820,Z2820⟩⟩,⟨⟨Z380,Z3994,Z380,Z380⟩,⟨Z1440,(R (R Z4920 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u60 Z2254 60),Z6408,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3018,(R Z7531 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z792 16),Z4134,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2501 49),Z6640,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3292,(R (R Z7652 u88 88) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R (R Z7802 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1141,Z4539,Z1141,Z1141⟩,⟨(R Z1865 u104 104),Z5661,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,(R Z7010 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z293,Z3773,Z293,Z293⟩,⟨Z1330,Z4755,Z1330,Z1330⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2852,Z7285,Z2852,Z2852⟩⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,⟨(R u93 Z1485 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),(R Z6472 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3061 60),Z7548,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4176,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5100,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R Z7672 u64 64) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7832 u64 64),(R u65 Z127 65)⟩,⟨Z1165,Z4584,Z1165,Z1165⟩,⟨Z1930,Z5715,Z1930,Z1930⟩,⟨Z2768,Z7084,Z2768,Z2768⟩⟩,⟨⟨(R u103 Z333 103),Z3829,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1362,Z4836,Z1362,Z1362⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,⟨Z2893,(R Z7493 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4071 u12 12) u76 76),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1506 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6528,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7575 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4350,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z6819 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R Z7706 u104 104),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7715,(R u1 Z5 1)⟩,⟨Z979,Z4363,Z979,Z979⟩,⟨(R Z1787 u39 39),Z5444,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R Z6827 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3635,(R Z7847 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨Z1173,Z4599,Z1173,Z1173⟩,⟨Z1945,Z5739,Z1945,Z1945⟩,⟨Z2774,Z7089,Z2774,Z2774⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3859,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1380,Z4854,Z1380,Z1380⟩,⟨Z2211,Z6220,Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z7499,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,(R (R Z4080 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1527 93),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z6540 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),(R Z7589 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R (R Z7747 u64 64) u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z1039 84),Z4431,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1824,Z5523,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6868 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,Z4690,Z1215,Z1215⟩,⟨(R Z1974 u104 104),Z5807,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,Z7125,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z364 16),Z3884,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1408,(R (R Z4907 u12 12) u76 76),Z1408,Z1408⟩,⟨(R Z2237 u111 111),(R Z6369 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7515,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4106 u12 12) u76 76),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6596,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨(R Z3234 u64 64),(R Z7629 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z7778,(R u65 Z62 65)⟩,⟨Z1111,Z4518,Z1111,Z1111⟩,⟨Z1841,Z5588,Z1841,Z1841⟩,⟨(R u84 Z2670 84),(R (R Z6974 u88 88) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z281,Z3729,Z281,Z281⟩,⟨(R u93 Z1293 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,Z6012,Z2046,Z2046⟩,⟨Z2828,Z7209,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4008,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6428,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3044,Z7537,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),Z4147,(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨Z1639,(R (R Z5042 u12 12) u76 76),Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3300,(R (R Z7660 u88 88) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R Z7810 u104 104),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z4550,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1870 u104 104),Z5670,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2743,(R (R Z7015 u64 64) u104 104),Z2743,Z2743⟩⟩,⟨⟨Z298,Z3799,Z298,Z298⟩,⟨Z1348,Z4800,Z1348,Z1348⟩,⟨(R Z2133 u106 106),(R Z6124 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2864 u64 64),(R Z7312 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4047,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6485 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3072 60),Z7553,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u84 Z923 84),Z4314,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1712,Z5139,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6719 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7683 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3395,Z7728,(R u1 Z16 1)⟩,⟨(R u84 Z1018 84),Z4376,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z1796 103),Z5464,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z6842,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3644,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1193,Z4615,Z1193,Z1193⟩,⟨Z1949,Z5752,Z1949,Z1949⟩,⟨Z2778,(R Z7094 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z345 103),Z3868,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,Z4864,Z1384,Z1384⟩,⟨Z2215,Z6244,Z2215,Z2215⟩,⟨Z2946,(R Z7503 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z558,(R (R Z4086 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1531 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6556,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3197,Z7599,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7753 u64 64),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4447,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z6889 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3691,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1222 u20 20),Z4704,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2019 103),Z5864,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2811 u39 39),(R Z7149 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z3975 u12 12) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1412,(R (R Z4911 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,⟨(R u60 Z3000 60),Z7524,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4115 u12 12) u76 76),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5020 u12 12) u76 76),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2490 49),(R Z6612 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,(R Z7640 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z7785,(R u65 Z66 65)⟩,⟨Z1119,(R Z4527 u106 106),Z1119,Z1119⟩,⟨Z1852,Z5612,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R Z6978 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1315,(R (R Z4742 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2050,(R Z6028 u64 64),Z2050,Z2050⟩,⟨Z2835,Z7245,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6444,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7541 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4155,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5047 u12 12) u76 76),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3310,(R (R Z7664 u88 88) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R (R Z7816 u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z1153,(R Z4562 u106 106),Z1153,Z1153⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5697,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z7028,Z2754,Z2754⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3813,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1354,Z4808,Z1354,Z1354⟩,⟨Z2156,(R Z6140 u104 104),Z2156,Z2156⟩,⟨Z2868,Z7364,Z2868,Z2868⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4051 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4980 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6500,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7559,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z934,Z4326,Z934,Z934⟩,⟨Z1735,Z5152,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6766,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R (R Z7687 u64 64) u88 88),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7735,(R u65 Z21 65)⟩,⟨(R u84 Z1025 84),Z4383,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1809 103),Z5472,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3651,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1198 u88 88),(R Z4652 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,(R Z5772 u106 106),Z1960,Z1960⟩,⟨Z2782,(R (R Z7110 u88 88) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z355 16),Z3876,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1394,(R Z4885 u106 106),Z1394,Z1394⟩,⟨Z2223,Z6280,Z2223,Z2223⟩,⟨(R u60 Z2959 60),(R Z7507 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),(R Z6568 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3205,(R Z7610 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7770 u104 104),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4476,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5541,Z1832,Z1832⟩,⟨(R u60 Z2633 60),(R Z6909 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z263,Z3710,Z263,Z263⟩,⟨(R Z1227 u20 20),Z4715,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5980,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2817,Z7156,Z2817,Z2817⟩⟩,⟨⟨Z372,Z3980,Z372,Z372⟩,⟨(R u60 Z1420 60),(R (R Z4916 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),Z6396,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3005 60),Z7528,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R Z4120 u12 12) u76 76),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1592 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3260 u111 111),(R (R Z7644 u88 88) u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R Z7799 u104 104),(R u65 Z70 65)⟩,⟨Z1131,Z4535,Z1131,Z1131⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6993 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨Z1323,(R (R Z4747 u12 12) u76 76),Z1323,Z1323⟩,⟨(R Z2054 u39 39),Z6064,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2846,Z7275,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1480 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2301 45),(R Z6460 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3055 60),(R (R Z7545 u64 64) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z883,Z4167,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5053 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6684,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3314,(R Z7669 u88 88),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R Z7829 u64 64),(R u65 Z118 65)⟩,⟨Z1158,Z4575,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5711,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,Z7054,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z328 79),Z3825,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1358,Z4821,Z1358,Z1358⟩,⟨Z2160,Z6164,Z2160,Z2160⟩,⟨(R (R Z2890 u88 88) u104 104),Z7490,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4066 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1503 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z6516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7570 u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),Z4334,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1751,Z5426,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z6798 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,(R Z7697 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7742 u104 104),(R u65 Z25 65)⟩,⟨(R u84 Z1035 84),Z4407,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R Z6860 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3671,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1205,(R Z4670 u106 106),Z1205,Z1205⟩,⟨Z1970,Z5782,Z1970,Z1970⟩,⟨Z2786,(R Z7116 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1402,Z4897,Z1402,Z1402⟩,⟨Z2230,(R Z6356 u88 88),Z2230,Z2230⟩,⟨Z2990,(R (R Z7511 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z714,(R (R Z4101 u12 12) u76 76),Z714,Z714⟩,⟨(R u29 Z1554 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2453 16),Z6580,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3209,(R Z7617 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z7774 u104 104),(R u1 Z42 1)⟩,⟨Z1095,Z4507,Z1095,Z1095⟩,⟨Z1836,Z5573,Z1836,Z1836⟩,⟨(R u84 Z2661 84),(R Z6951 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z273,Z3718,Z273,Z273⟩,⟨(R u93 Z1281 93),Z4731,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z5996,Z2042,Z2042⟩,⟨(R u103 Z2821 103),(R Z7169 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3996,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u84 Z1441 84),(R (R Z4952 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2256 60),Z6412,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3037,Z7532,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z793 16),Z4135,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1606,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6644,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3293,(R Z7653 u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R Z7805 u104 104),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),Z4540,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z5662,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,(R Z7011 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z294,Z3774,Z294,Z294⟩,⟨Z1337,Z4758,Z1337,Z1337⟩,⟨(R u45 Z2084 45),Z6084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z7307,Z2853,Z2853⟩⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,⟨(R u93 Z1486 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z6473 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3062 60),Z7549,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4183,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5104,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6700 u64 64),Z2522,Z2522⟩,⟨Z3318,(R Z7675 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7835,(R u65 Z128 65)⟩,⟨Z1167,Z4586,Z1167,Z1167⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨Z2770,Z7085,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1368,Z4844,Z1368,Z1368⟩,⟨Z2198,Z6192,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z7494,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4074 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R Z6532 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,(R Z7576 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z967 84),Z4351,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1762 u106 106),Z5434,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2554 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3355,(R Z7708 u104 104),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7716,(R u1 Z8 1)⟩,⟨Z980,Z4364,Z980,Z980⟩,⟨(R Z1788 u39 39),Z5455,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z6839,Z2574,Z2574⟩⟩,⟨⟨(R Z163 u12 12),Z3639,(R Z7848 u64 64),(R Z163 u12 12)⟩,⟨Z1186,Z4603,Z1186,Z1186⟩,⟨Z1946,Z5742,Z1946,Z1946⟩,⟨Z2775,Z7091,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z342 103),Z3860,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1381,Z4855,Z1381,Z1381⟩,⟨Z2212,Z6224,Z2212,Z2212⟩,⟨(R u113 Z2934 113),(R Z7500 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4082 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1528 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),Z6544,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z7590,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7748,(R u65 Z30 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4436,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6871,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3679,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,Z4691,Z1216,Z1216⟩,⟨(R Z1976 u104 104),Z5809,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2808 u39 39),(R Z7129 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨Z1409,(R (R Z4908 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2238 u111 111),(R Z6371 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2997 u106 106),Z7516,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4107 u12 12) u76 76),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6600 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R Z3235 u64 64),(R (R Z7635 u88 88) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,Z7779,(R u65 Z63 65)⟩,⟨Z1114,Z4519,Z1114,Z1114⟩,⟨Z1846,Z5598,Z1846,Z1846⟩,⟨(R u84 Z2673 84),(R Z6975 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z282,Z3733,Z282,Z282⟩,⟨Z1304,(R (R Z4739 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2047,Z6016,Z2047,Z2047⟩,⟨(R u103 Z2830 103),Z7212,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4011,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6432,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3046 u124 124),(R Z7538 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4148,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨Z1645,(R (R Z5043 u12 12) u76 76),Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3304,(R (R Z7661 u88 88) u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R (R Z7811 u64 64) u104 104),(R u1 Z101 1)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨Z2748,Z7020,Z2748,Z2748⟩⟩,⟨⟨Z299,Z3800,Z299,Z299⟩,⟨Z1349,Z4802,Z1349,Z1349⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨(R Z2865 u64 64),Z7323,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,⟨(R u93 Z1493 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6488 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7554,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4315,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1723,Z5142,Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R Z6723 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R (R Z7684 u64 64) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7732 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),Z4378,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1797 103),Z5468,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),(R Z6847 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3645,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1195 u88 88),Z4616,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1950,Z5757,Z1950,Z1950⟩,⟨Z2779,Z7100,Z2779,Z2779⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3873,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1385,Z4867,Z1385,Z1385⟩,⟨Z2217,(R Z6248 u88 88),Z2217,Z2217⟩,⟨(R u60 Z2949 60),(R (R Z7504 u88 88) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4087 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6560,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3198,(R Z7605 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7761,Z35⟩,⟨(R u29 Z1056 29),Z4454,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1829,Z5536,Z1829,Z1829⟩,⟨(R u113 Z2616 113),(R Z6893 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨(R Z1223 u20 20),Z4706,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2022 103),Z5956,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2812 u39 39),Z7152,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z369,(R (R Z3976 u12 12) u76 76),Z369,Z369⟩,⟨Z1413,(R (R Z4912 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2243,Z6384,Z2243,Z2243⟩,⟨(R u60 Z3002 60),Z7525,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4116 u12 12) u76 76),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2491 49),(R Z6616 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3255,(R Z7641 u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7789,(R u65 Z67 65)⟩,⟨Z1121,Z4530,Z1121,Z1121⟩,⟨Z1853,(R Z5618 u106 106),Z1853,Z1853⟩,⟨Z2705,(R Z6979 u88 88),Z2705,Z2705⟩⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,⟨Z1316,(R (R (R Z4744 u12 12) u76 76) u106 106),Z1316,Z1316⟩,⟨(R Z2051 u39 39),Z6048,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2840,Z7254,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R Z4022 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R Z6448 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),(R Z7542 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4156,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5049 u12 12) u76 76),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u124 124),(R (R Z7665 u88 88) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R (R Z7817 u64 64) u104 104),(R u65 Z115 65)⟩,⟨Z1154,(R Z4564 u106 106),Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5701,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2755,Z7029,Z2755,Z2755⟩⟩,⟨⟨(R Z323 u39 39),Z3818,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,Z4809,Z1355,Z1355⟩,⟨Z2157,Z6144,Z2157,Z2157⟩,⟨Z2871,(R Z7371 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4052 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1500,(R (R Z4981 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2329,(R Z6504 u104 104),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7560 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4328,Z936,Z936⟩,⟨Z1736,(R Z5158 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z7688,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7739,(R u65 Z22 65)⟩,⟨(R u84 Z1029 84),Z4388,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R Z6856 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3653,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1199 u88 88),(R Z4655 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,Z5774,Z1967,Z1967⟩,⟨Z2783,(R Z7111 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z356,Z3877,Z356,Z356⟩,⟨Z1395,(R Z4887 u106 106),Z1395,Z1395⟩,⟨Z2224,Z6288,Z2224,Z2224⟩,⟨(R u60 Z2962 60),(R Z7508 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z671,(R (R (R Z4096 u12 12) u76 76) u106 106),Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),(R Z6572 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3206,Z7614,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R Z7771 u104 104),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4491,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨(R u60 Z2639 60),Z6911,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z267,Z3712,Z267,Z267⟩,⟨(R u29 Z1255 29),Z4716,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5984 u88 88),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2818,(R Z7157 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z373 16),Z3990,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u60 Z1426 60),(R (R Z4917 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),(R Z6400 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3006 60),Z7529,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4130,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5027 u12 12) u76 76),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2495 49),Z6632,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u111 111),(R Z7645 u88 88),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,(R Z7800 u104 104),(R u65 Z71 65)⟩,⟨Z1139,Z4536,Z1139,Z1139⟩,⟨Z1860,Z5652,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z7001 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,Z3763,Z291,Z291⟩,⟨Z1327,(R (R Z4749 u12 12) u76 76),Z1327,Z1327⟩,⟨(R Z2055 u39 39),Z6068,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2847,Z7280,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z452 65),Z4030,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3056 60),Z7546,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4174,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5056 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6688 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3315 u124 124),(R Z7670 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7830,(R u65 Z125 65)⟩,⟨Z1160,Z4576,Z1160,Z1160⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2763,Z7082,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z330 103),Z3826,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1359,Z4822,Z1359,Z1359⟩,⟨Z2162,(R Z6168 u64 64),Z2162,Z2162⟩,⟨(R (R Z2891 u88 88) u104 104),Z7491,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z4067 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1504 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z6520,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7571 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),Z4336,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1759 u106 106),Z5427,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4415,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z6861 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3672,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1209,Z4675,Z1209,Z1209⟩,⟨(R Z1971 u104 104),Z5784,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,(R (R Z7117 u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z361 16),Z3881,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1404,Z4899,Z1404,Z1404⟩,⟨Z2231,Z6360,Z2231,Z2231⟩,⟨(R (R Z2993 u106 106) u124 124),Z7512,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z715,(R (R Z4102 u12 12) u76 76),Z715,Z715⟩,⟨(R u29 Z1555 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6584,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,Z7621,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R (R Z7775 u64 64) u104 104),(R u1 Z43 1)⟩,⟨Z1101,Z4510,Z1101,Z1101⟩,⟨Z1837,Z5576,Z1837,Z1837⟩,⟨(R u84 Z2664 84),Z6956,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z275,Z3719,Z275,Z275⟩,⟨(R u93 Z1286 93),(R (R Z4733 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R Z6000 u104 104),Z2043,Z2043⟩,⟨Z2822,(R Z7203 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4000,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u84 Z1444 84),(R (R Z4953 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2259 60),Z6416,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3038,Z7533,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z797 16),Z4136,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1618 16),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2506 113),Z6648,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3294,(R Z7654 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R Z7806 u104 104),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z4546,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),Z5666,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2737,(R Z7012 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z295,Z3793,Z295,Z295⟩,⟨Z1341,Z4764,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6088,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,(R Z7308 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z476,Z4043,Z476,Z476⟩,⟨(R u93 Z1488 93),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z6476 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3066 60),Z7550,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4184,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5109,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6704,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R Z7676 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7840,(R u65 Z129 65)⟩,⟨Z1170,Z4588,Z1170,Z1170⟩,⟨Z1937,Z5721,Z1937,Z1937⟩,⟨Z2771,Z7086,Z2771,Z2771⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3831,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1369,Z4845,Z1369,Z1369⟩,⟨Z2199,Z6196,Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z7495,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4075 u12 12) u76 76),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1508 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z6533,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R (R Z7577 u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4354,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1763 u106 106),(R Z5436 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2555 113),(R Z6822 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7709 u104 104),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38697 ok38697)
