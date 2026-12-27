import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s18511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715425586424339398702) (lf 57349) (lf 57349)) (node (lf 35737953558569) (lf 135252279214136) (lf 35737953558569) (lf 35737953558569)) (lf 778267) (lf 3178821)) (node (node (lf 149538950348814) (lf 7896071254737473241142) (lf 149538950348814) (lf 149538950348814)) (node (lf 1441187619047669792) (lf 1153052360986968152) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 15906676901) (lf 3408255)) (node (node (lf 1351717) (lf 16509747227) (lf 1351717) (lf 1351717)) (lf 119311039013061) (lf 7584210991) (lf 117660831105102)) (node (node (lf 11142112669538808283150) (lf 135249997512726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1728595) (lf 1693417238545760312) (lf 7896125281440327368728))) (node (node (node (lf 4764803079) (lf 7527136368864564609070) (lf 4764803079) (lf 4764803079)) (node (lf 101717107974313) (lf 130855843250256) (lf 101717107974313) (lf 101717107974313)) (lf 778319) (lf 3490127)) (node (node (lf 100615582834835) (lf 8855401025763917086774) (lf 100615582834835) (lf 100615582834835)) (lf 97926681079912863791333380) (lf 16040911015) (lf 1080953530968047640)) (node (node (lf 100617059377319) (lf 118756383326216) (lf 100617059377319) (lf 100617059377319)) (lf 5302231115) (lf 1657386792662138960) (lf 8264898033328603856920)) (node (node (lf 12282405043) (lf 15972810784) (lf 12282405043) (lf 12282405043)) (lf 103366625961301253300994070) (lf 3416479) (lf 7084360464600666636328))) (node (node (node (lf 2751668233) (lf 963865983540953134) (lf 2751668233) (lf 2751668233)) (node (lf 499755) (lf 8560181064089500958776) (lf 499755) (lf 499755)) (lf 140752589668568) (lf 3375457)) (node (node (lf 31338296188951) (lf 1080969471202017344) (lf 31338296188951) (lf 31338296188951)) (lf 963880284776317062) (lf 1080992019110461608) (lf 864790095440904244)) (node (node (lf 31338833158153) (lf 8560181037701221892104) (lf 31338833158153) (lf 31338833158153)) (lf 44535523106831) (lf 16443662515) (lf 7527055291976643887128)) (node (node (lf 16443187381) (lf 1108016358136594464) (lf 16443187381) (lf 16443187381)) (lf 9076770979996205891734) (lf 3490073) (lf 6715398563727063498796))) (node (node (node (lf 1417355) (lf 8265042163909842763828) (lf 1417355) (lf 1417355)) (node (lf 4362592303) (lf 1153049061109858372) (lf 4362592303) (lf 4362592303)) (lf 1925283) (lf 3408241)) (node (node (lf 12751913102) (lf 1080976068271833164) (lf 12751913102) (lf 12751913102)) (lf 57729796874309) (lf 13429720636300764741676) (lf 918841539252813888)) (node (node (lf 3154485291) (lf 90169483231246) (lf 3154485291) (lf 3154485291)) (lf 62128917192781) (lf 135805928259766) (lf 819738700300075032)) (node (node (lf 135802102669463) (lf 9076870031144286797860) (lf 135802102669463) (lf 135802102669463)) (lf 6510288921) (lf 3506479) (lf 864785691690139692)))) (node (node (node (node (lf 1597575) (lf 810743596075876398) (lf 1597575) (lf 1597575)) (node (lf 3825655849) (lf 127556503011396) (lf 3825655849) (lf 3825655849)) (lf 1827019) (lf 3342661)) (node (node (lf 1466515) (lf 7896107283534492270646) (lf 1466515) (lf 1466515)) (lf 140750441922744) (lf 7449944167) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 828737101985218568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 119310502109321) (lf 132507192090799) (lf 117660831105108)) (node (node (lf 11142328850567594819598) (lf 9076870023447705403414) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1089988771729391762) (lf 1999084) (lf 963853888912998424))) (node (node (node (lf 9597689991) (lf 8265006131814288850990) (lf 9597689991) (lf 9597689991)) (node (lf 101717107875993) (lf 129756868477016) (lf 101717107875993) (lf 101717107875993)) (lf 1843297) (lf 3375445)) (node (node (lf 14429659287) (lf 900825484228100160) (lf 14429659287) (lf 14429659287)) (lf 1026932878649893058) (lf 1908841) (lf 92369916166184)) (node (node (lf 127005875364007) (lf 17180983304) (lf 127005875364007) (lf 127005875364007)) (lf 1679437) (lf 141303419363561) (lf 7084324427007554584600)) (node (node (lf 16308953267) (lf 936849882931986464) (lf 16308953267) (lf 16308953267)) (lf 122610110881991) (lf 3547567) (lf 7527136365566029725736))) (node (node (node (lf 92919001325703) (lf 8855401021365870575662) (lf 92919001325703) (lf 92919001325703)) (node (lf 516123) (lf 1153035866164822072) (lf 516123) (lf 516123)) (lf 106994141370981130044981282) (lf 3490145)) (node (node (lf 48932092911641) (lf 8855401031261475225664) (lf 48932092911641) (lf 48932092911641)) (lf 1646665) (lf 7449976939) (lf 1008905283517022260)) (node (node (lf 10920940896786378424328) (lf 8781587002582412951560) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 100948774286038799349235726) (lf 16443662517) (lf 8264925054926368129048)) (node (node (lf 31339772698647) (lf 101166076067876) (lf 31339772698647) (lf 31339772698647)) (lf 53332287348821) (lf 3195173) (lf 8264925065921484406828))) (node (node (node (lf 1171471) (lf 963869282075787316) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 8781623065464292442182) (lf 516143) (lf 516143)) (lf 7315726437) (lf 3252619)) (node (node (lf 122058542596238) (lf 117653516222542) (lf 122058542596238) (lf 122058542596238)) (lf 57729259970569) (lf 130307900154029) (lf 107215269298240)) (node (node (lf 15772000427) (lf 130851414065166) (lf 15772000427) (lf 15772000427)) (lf 6510223433) (lf 7986913385) (lf 8855256894083166552088)) (node (node (lf 135802505322663) (lf 130853024677926) (lf 135802505322663) (lf 135802505322663)) (lf 123709622509721) (lf 3424567) (lf 8265042159511796252716)))) (node (node (node (node (lf 1597587) (lf 7084369475098456277038) (lf 1597587) (lf 1597587)) (node (lf 31339638497305) (lf 114362497499206) (lf 31339638497305) (lf 31339638497305)) (lf 6510321741) (lf 3293511)) (node (node (lf 1253523) (lf 7896125297933001785398) (lf 1253523) (lf 1253523)) (lf 581699) (lf 7986798663) (lf 864780748853870616)) (node (node (lf 125906229502117) (lf 8560027915313891016712) (lf 125906229502117) (lf 125906229502117)) (lf 128107132035209) (lf 131957436268718) (lf 1080981571400237142)) (node (node (lf 855780147877691534) (lf 972868784883023904) (lf 855780147877691534) (lf 855780147877691534)) (lf 12544308438262711230532) (lf 210014103650366) (lf 1008889885857841176))) (node (node (node (lf 10134610055) (lf 8855337970971087274030) (lf 10134610055) (lf 10134610055)) (node (lf 7084382990303170461848) (lf 130857453863016) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12986944728738600452128) (lf 3408215)) (node (node (lf 12282159251) (lf 918839882334961728) (lf 12282159251) (lf 12282159251)) (lf 47834058006599) (lf 7584161833) (lf 1008913530458210348)) (node (node (lf 8486322021408760414342) (lf 7305793433487435923464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 130306155323595) (lf 132507057856721) (lf 774702704428941336)) (node (node (lf 11363464596172608782372) (lf 936857579513495584) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 135804250415255) (lf 3227913) (lf 8265006128515753967656))) (node (node (node (lf 92369178402950) (lf 8855256909476329340980) (lf 92369178402950) (lf 92369178402950)) (node (lf 1564843) (lf 7674737355146901635140) (lf 1564843) (lf 1564843)) (lf 1876163) (lf 3178857)) (node (node (lf 14563877015) (lf 1008916274136858696) (lf 14563877015) (lf 14563877015)) (lf 40136939708425) (lf 16040943819) (lf 100066497511478)) (node (node (lf 101716168319113) (lf 9076770936559321677832) (lf 101716168319113) (lf 101716168319113)) (lf 53331750412365) (lf 974951) (lf 7527082313574408159256)) (node (node (lf 34638307581975) (lf 118758262374436) (lf 34638307581975) (lf 34638307581975)) (lf 6510288983) (lf 3326247) (lf 810742496564248620))) (node (node (node (lf 95667109314694) (lf 1080962874132299828) (lf 95667109314694) (lf 95667109314694)) (node (lf 12819292335) (lf 8781623070961850581072) (lf 12819292335) (lf 12819292335)) (lf 7315693605) (lf 3449251)) (node (node (lf 6510092321) (lf 1080981565829988430) (lf 6510092321) (lf 6510092321)) (lf 57730333745161) (lf 16175177901) (lf 1080969474624847936)) (node (node (lf 1417261) (lf 9076770939857856561166) (lf 1417261) (lf 1417261)) (lf 123709085556937) (lf 7986683961) (lf 864774696976515096)) (node (node (lf 9076653869361651925142) (lf 107764488110136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123159866687640) (lf 3350935) (lf 7896125292435443646508)))) (node (node (node (node (lf 4630814725) (lf 7896026214343152943150) (lf 4630814725) (lf 4630814725)) (node (lf 4362543145) (lf 135253218738246) (lf 4362543145) (lf 4362543145)) (lf 6510338127) (lf 3457357)) (node (node (lf 12080840850) (lf 1080963973643878454) (lf 12080840850) (lf 12080840850)) (lf 1728707) (lf 16577798375) (lf 107212584943640)) (node (node (lf 1368103) (lf 101164197019656) (lf 1368103) (lf 1368103)) (lf 8560226109437932765320) (lf 62129856946281) (lf 6715371531134182948888)) (node (node (lf 1071961176664227982) (lf 13959299104) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 65426915254295) (lf 17248821441) (lf 8855446045267516456984))) (node (node (node (lf 13355901063) (lf 95663149400110) (lf 13355901063) (lf 13355901063)) (node (lf 864792845495894168) (lf 17181818990) (lf 864792845495894168) (lf 864792845495894168)) (lf 141302345490641) (lf 3359067)) (node (node (lf 14429905047) (lf 8855355995265201438784) (lf 14429905047) (lf 14429905047)) (lf 98531217821732469624815622) (lf 132506789388457) (lf 107214061289518)) (node (node (lf 57727112241189) (lf 9076680864566774104072) (lf 57727112241189) (lf 57727112241189)) (lf 15906513101) (lf 1990771) (lf 6641611576436974796824)) (node (node (lf 101716973740197) (lf 1107999865461932064) (lf 101716973740197) (lf 101716973740197)) (lf 135804653068487) (lf 3457297) (lf 1008898681950863400))) (node (node (node (lf 1400971) (lf 864790090139303988) (lf 1400971) (lf 1400971)) (node (lf 4362575917) (lf 8560226106682844512324) (lf 4362575917) (lf 4362575917)) (lf 1892547) (lf 3195245)) (node (node (lf 14563877001) (lf 963882476215320652) (lf 14563877001) (lf 14563877001)) (lf 57730333745223) (lf 1941613) (lf 1008913531129298998)) (node (node (lf 1044928033423917192) (lf 9529720846) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 62128917192783) (lf 7986667575) (lf 8855247886883911794712)) (node (node (lf 101717107957911) (lf 134151425392676) (lf 101717107957911) (lf 101717107957911)) (lf 53332287332425) (lf 3440941) (lf 819749695416352812))) (node (node (node (lf 5436088329) (lf 7379562420672666271798) (lf 5436088329) (lf 5436088329)) (node (lf 11806208975238779568160) (lf 9076870055333542608976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443580645) (lf 3219847)) (node (node (lf 1351843) (lf 8855446079352376918102) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 8855504637150434525356) (lf 1080973874818842696)) (node (node (lf 15906218149) (lf 91269531746326) (lf 15906218149) (lf 15906218149)) (lf 123159329734856) (lf 7047159865) (lf 900803493592891416)) (node (node (lf 1515577) (lf 127555697705016) (lf 1515577) (lf 1515577)) (lf 778333) (lf 3473729) (lf 963864884029325356))))) (node (node (node (node (node (lf 1138823) (lf 7084360467899201519662) (lf 1138823) (lf 1138823)) (node (lf 35737953558553) (lf 108864805060676) (lf 35737953558553) (lf 35737953558553)) (lf 680011) (lf 3195205)) (node (node (lf 1225023081257484296) (lf 8265006136212335362102) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 1441187618913452064) (lf 1153056759033544792) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 16443547845) (lf 3441023)) (node (node (lf 29140078370853) (lf 9076437670186895654920) (lf 29140078370853) (lf 29140078370853)) (lf 128107132035269) (lf 62129856700463) (lf 123156241842254)) (node (node (lf 11142328850567594852390) (lf 8781587010278994346006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 5839167571) (lf 17248985325) (lf 8265060162915189489688))) (node (node (node (lf 2617434119) (lf 864786791201767470) (lf 2617434119) (lf 2617434119)) (node (lf 101717107974297) (lf 135253889826896) (lf 101717107974297) (lf 101717107974297)) (lf 15101321431) (lf 3539279)) (node (node (lf 118207768879251) (lf 8855446061760190873654) (lf 118207768879251) (lf 118207768879251)) (lf 97926681115941660810297348) (lf 16577781959) (lf 1080971123154092056)) (node (node (lf 127005338443943) (lf 127552476479496) (lf 127005338443943) (lf 127005338443943)) (lf 15772262603) (lf 132507192107241) (lf 6420241640352802766872)) (node (node (lf 12148170899) (lf 16375513120) (lf 12148170899) (lf 12148170899)) (lf 103367511432038939215151126) (lf 3449251) (lf 8264952085320225423400))) (node (node (node (lf 4899151881) (lf 1008901980485746734) (lf 4899151881) (lf 4899151881)) (node (lf 499739) (lf 7969930289725995352120) (lf 499739) (lf 499739)) (lf 140752589668560) (lf 3408225)) (node (node (lf 48930482233367) (lf 963875879145603136) (lf 48930482233367) (lf 48930482233367)) (lf 1035937878814244998) (lf 1049465172316979368) (lf 878307492533633076)) (node (node (lf 57728185999397) (lf 9076689871766028861448) (lf 57728185999397) (lf 57728185999397)) (lf 61028331806735) (lf 16577880275) (lf 783709903281045528)) (node (node (lf 16443154597) (lf 91270471270436) (lf 16443154597) (lf 16443154597)) (lf 9076798002144061472918) (lf 3211553) (lf 7084333445201925619756))) (node (node (node (lf 1679499) (lf 8855337974269622157364) (lf 1679499) (lf 1679499)) (node (lf 532543) (lf 7969930297422576746566) (lf 532543) (lf 532543)) (lf 1990851) (lf 3457393)) (node (node (lf 14899396750) (lf 8265105227498765598796) (lf 14899396750) (lf 14899396750)) (lf 44535120437257) (lf 13429734148748914294828) (lf 105564055650368)) (node (node (lf 7181033515) (lf 6789140487533087719438) (lf 7181033515) (lf 7181033515)) (lf 6510223437) (lf 135805928128694) (lf 819738700702728216)) (node (node (lf 100617327796375) (lf 101166210285606) (lf 100617327796375) (lf 100617327796375)) (lf 5973286937) (lf 3522863) (lf 864785692092792876)))) (node (node (node (node (lf 1204363) (lf 7896017207143898185774) (lf 1204363) (lf 1204363)) (node (lf 3825655833) (lf 130855037943876) (lf 3825655833) (lf 3825655833)) (lf 1728715) (lf 3162439)) (node (node (lf 1728659) (lf 8265042165009354391606) (lf 1728659) (lf 1728659)) (lf 17181450430) (lf 7047274567) (lf 783715955561054232)) (node (node (lf 88255274414891845003001860) (lf 6125057697579801018376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 128106595131529) (lf 132507192058031) (lf 123158389325908)) (node (node (lf 96218744414351) (lf 11006148640) (lf 96218744414351) (lf 96218744414351)) (lf 64327403610181) (lf 210014640652382) (lf 1008889885857792024))) (node (node (node (lf 10134560903) (lf 8855301942174068244526) (lf 10134560903) (lf 10134560903)) (node (lf 106115288703145) (lf 130856380121176) (lf 106115288703145) (lf 106115288703145)) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 100615582834823) (lf 7896107289032050409536) (lf 100615582834823) (lf 100615582834823)) (lf 125357748953282) (lf 7584161895) (lf 1008913530189774888)) (node (node (lf 6715398561535624495238) (lf 7231952413996934955016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 59928820162629) (lf 132507192074449) (lf 7379472332187444281368)) (node (node (lf 16308920467) (lf 972878680487821344) (lf 16308920467) (lf 16308920467)) (lf 122610110881943) (lf 3383707) (lf 864783492666884136))) (node (node (node (lf 110511187370119) (lf 8855446057362144362542) (lf 110511187370119) (lf 110511187370119)) (node (lf 417835) (lf 9076770962947600744504) (lf 417835) (lf 417835)) (lf 1892581) (lf 3514795)) (node (node (lf 10330573028833030774792) (lf 8855446067257749012544) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 44535120453701) (lf 16040960235) (lf 1008913530995081268)) (node (node (lf 101716168335497) (lf 9076734907762302648328) (lf 101716168335497) (lf 101716168335497)) (lf 100949364644900102929465358) (lf 16443547829) (lf 8855220865286147522584)) (node (node (lf 65424767508519) (lf 107763145932836) (lf 65424767508519) (lf 65424767508519)) (lf 5973401685) (lf 3227941) (lf 7084360466799689891884))) (node (node (node (lf 5301985295) (lf 1008905279020580916) (lf 5301985295) (lf 5301985295)) (node (lf 12953575607) (lf 9076770970644182138950) (lf 12953575607) (lf 12953575607)) (lf 7047258181) (lf 3375481)) (node (node (lf 4362346521) (lf 123151745450062) (lf 4362346521) (lf 4362346521)) (lf 57730333810761) (lf 16175177957) (lf 963877535526600768)) (node (node (lf 11745452171) (lf 135249460641806) (lf 11745452171) (lf 11745452171)) (lf 7583965257) (lf 7986913369) (lf 7379562404179991855128)) (node (node (lf 135801968320663) (lf 135251071254566) (lf 135801968320663) (lf 135801968320663)) (lf 119311441666201) (lf 3359035) (lf 8855337969871575646252)))) (node (node (node (node (lf 873787397950750854) (lf 7379517380278345973806) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3825639465) (lf 118760544075846) (lf 3825639465) (lf 3825639465)) (lf 6241820749) (lf 3342663)) (node (node (lf 12147957907) (lf 8855355989767643299894) (lf 12147957907) (lf 12147957907)) (lf 1614019) (lf 7986798631) (lf 878307490654584856)) (node (node (lf 810742502202319010) (lf 91268592222216) (lf 810742502202319010) (lf 810742502202319010)) (lf 128107668906121) (lf 131957436235950) (lf 1080987066810892384)) (node (node (lf 1071961176664260774) (lf 1107976775717404704) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1761367) (lf 1720439936224313406) (lf 1080947480969510936))) (node (node (node (lf 11208351879) (lf 918829986730311726) (lf 11208351879) (lf 11208351879)) (node (lf 864792845495992488) (lf 135255500439656) (lf 864792845495992488) (lf 864792845495992488)) (lf 12986944728738332016672) (lf 3424599)) (node (node (lf 14429642899) (lf 918839882737614912) (lf 14429642899) (lf 14429642899)) (lf 98531217821735768226848834) (lf 7047028777) (lf 819750800632234030)) (node (node (lf 1384489) (lf 7674728314962298044424) (lf 1384489) (lf 1384489)) (lf 14027432139) (lf 141303419347153) (lf 7895981166252251250712)) (node (node (lf 93091568025198314593337380) (lf 972886377069330464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804116164807) (lf 3293449) (lf 8265042157312772997160))) (node (node (node (lf 109961364447366) (lf 7379562419573154644020) (lf 109961364447366) (lf 109961364447366)) (node (lf 1466539) (lf 7969885260326791331908) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3211625)) (node (node (lf 101715094462601) (lf 1080973869248528456) (lf 101715094462601) (lf 101715094462601)) (lf 48933703852103) (lf 16040943787) (lf 107214598160438)) (node (node (lf 128105521160329) (lf 1153049057083326472) (lf 128105521160329) (lf 128105521160329)) (lf 62127843434573) (lf 974935) (lf 810731501045317656)) (node (node (lf 65424633159703) (lf 127554355527716) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348761) (lf 3457321) (lf 7896017206044386557996))) (node (node (node (lf 2214715401) (lf 8265105214304626065460) (lf 2214715401) (lf 2214715401)) (node (lf 1564855) (lf 9076770976141740277840) (lf 1564855) (lf 1564855)) (lf 7852564549) (lf 3506553)) (node (node (lf 1297089473536073752) (lf 1080987063388209230) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 128106595147973) (lf 15906676941) (lf 109964249645128)) (node (node (lf 1351112876580225060) (lf 936831191234117654) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 132505178579145) (lf 7852597337) (lf 7896071238244798824472)) (node (node (lf 9076626847213796245654) (lf 108863999754296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 119311374549144) (lf 3375425) (lf 94563637772332)))) (node (node (node (node (lf 1105927) (lf 8264961095818015064110) (lf 1105927) (lf 1105927)) (node (lf 4362543129) (lf 17181491270) (lf 4362543129) (lf 4362543129)) (lf 794719) (lf 3490125)) (node (node (lf 1237015) (lf 1008906378532257846) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 15638257863) (lf 963877532842246168)) (node (node (lf 30239724216359) (lf 107761266884616) (lf 30239724216359) (lf 30239724216359)) (lf 8560262138234951729288) (lf 62129856913489) (lf 7084306412609045069848)) (node (node (lf 8781505959233624260750) (lf 14496235552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 65426781003847) (lf 141303419248833) (lf 7084333443002902364200))) (node (node (node (lf 13356032135) (lf 963865983540903982) (lf 13356032135) (lf 13356032135)) (node (lf 864792845361676440) (lf 135256305746036) (lf 864792845361676440) (lf 864792845361676440)) (lf 141302345441489) (lf 3391835)) (node (node (lf 7896026202252887867526) (lf 105558754050112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 127008023060679) (lf 128108474212521) (lf 1008901984982138926)) (node (node (lf 31338833174537) (lf 1153029265873731592) (lf 31338833174537) (lf 31338833174537)) (lf 15906480325) (lf 13651122103080490516530) (lf 6715398552731947221016)) (node (node (lf 12416622771) (lf 140751447654432) (lf 12416622771) (lf 12416622771)) (lf 135804116066455) (lf 3490065) (lf 8265105207707556298792))) (node (node (node (lf 1663115) (lf 7896071253637961613364) (lf 1663115) (lf 1663115)) (node (lf 4094074925) (lf 1153035866970128452) (lf 4094074925) (lf 4094074925)) (lf 1892515) (lf 3244397)) (node (node (lf 14564139161) (lf 1008918473160114252) (lf 14564139161) (lf 14564139161)) (lf 48933166964745) (lf 62129722466349) (lf 1080963977066709046)) (node (node (lf 8560118005452542083208) (lf 828740400520101902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6510223439) (lf 135805995245751) (lf 7084369463003828371480)) (node (node (lf 135802505339063) (lf 135250937036836) (lf 135802505339063) (lf 135802505339063)) (lf 6510288981) (lf 3506477) (lf 7896026213243641315372))) (node (node (node (lf 149535728975880) (lf 7527136373262611120182) (lf 149535728975880) (lf 149535728975880)) (node (lf 1441187619047702584) (lf 1153052360450097232) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241477) (lf 3416479)) (node (node (lf 1368227) (lf 101158828113947) (lf 1368227) (lf 1368227)) (lf 128107668906183) (lf 1957999) (lf 112163272900684)) (node (node (lf 129753983303844) (lf 101165136543766) (lf 129753983303844) (lf 129753983303844)) (lf 131955422757064) (lf 1693418338862825560) (lf 8265042148516679974936)) (node (node (lf 35737953558581) (lf 129754720993336) (lf 35737953558581) (lf 35737953558581)) (lf 761939) (lf 3506497) (lf 8265105209906579554348))))) (node (node (node (node (node (lf 1204359) (lf 7527082325669036064814) (lf 1204359) (lf 1204359)) (node (lf 4362543159) (lf 114362363281476) (lf 4362543159) (lf 4362543159)) (lf 12765570287955020955674) (lf 3227973)) (node (node (lf 149538950348808) (lf 8855301946572114755638) (lf 149538950348808) (lf 149538950348808)) (node (lf 141300197744825) (lf 1153056760912593012) (lf 141300197744825) (lf 141300197744825)) (lf 16443547813) (lf 3473791)) (node (node (lf 29140078338053) (lf 9076473698983914684424) (lf 29140078338053) (lf 29140078338053)) (lf 114912455598217) (lf 7449927727) (lf 123158389325902)) (node (node (lf 11142328842320922066958) (lf 8781623039076013375510) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 16309215443) (lf 2097396) (lf 8855355973274968883224))) (node (node (node (lf 4764917767) (lf 864786791604420654) (lf 4764917767) (lf 4764917767)) (node (lf 106115288719529) (lf 17181573200) (lf 106115288719529) (lf 106115288719529)) (lf 1843423) (lf 3178833)) (node (node (lf 10268893319) (lf 7527172407557188288576) (lf 10268893319) (lf 10268893319)) (lf 1026932878649893058) (lf 16577781927) (lf 810740302842593320)) (node (node (lf 100616656707719) (lf 130851011411976) (lf 100616656707719) (lf 100616656707719)) (lf 13758980235) (lf 141303419363565) (lf 6641602569237720039448)) (node (node (lf 16308936883) (lf 16509747232) (lf 16308936883) (lf 16308936883)) (lf 119311441748167) (lf 3482023) (lf 7084369471799921393704))) (node (node (node (lf 4899282953) (lf 1080959575597416494) (lf 4899282953) (lf 4899282953)) (node (lf 516147) (lf 8560226100085774745656) (lf 516147) (lf 516147)) (lf 140752589619408) (lf 3440993)) (node (node (lf 31338296188937) (lf 1008911876090396736) (lf 31338296188937) (lf 31338296188937)) (lf 8486466154191170060422) (lf 1080992019110232232) (lf 107214463991860)) (node (node (lf 57727112224777) (lf 7969930263337716285448) (lf 57727112224777) (lf 57727112224777)) (lf 61028197556295) (lf 2007157) (lf 783709903683698712)) (node (node (lf 1098979476296319140) (lf 6789149506826970382372) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076798001593970114710) (lf 3244321) (lf 783720898397323308))) (node (node (node (lf 1679533) (lf 8265060178308352278580) (lf 1679533) (lf 1679533)) (node (lf 4228309039) (lf 8560226107782356140102) (lf 4228309039) (lf 4228309039)) (lf 1990819) (lf 3482023)) (node (node (lf 14899724438) (lf 8855401037858544992332) (lf 14899724438) (lf 14899724438)) (lf 57730333745221) (lf 16175177963) (lf 107215269249088)) (node (node (lf 11745468587) (lf 101164599672846) (lf 11745468587) (lf 11745468587)) (lf 7583965261) (lf 1112522164304265398) (lf 7896026202248525037592)) (node (node (lf 135801968418983) (lf 118758396592166) (lf 135801968418983) (lf 135801968418983)) (lf 103971162662587912732344344) (lf 3391797) (lf 7896071249239915102252)))) (node (node (node (node (lf 1335435) (lf 8264952088618760306734) (lf 1335435) (lf 1335435)) (node (lf 35737953542169) (lf 135253084520516) (lf 35737953542169) (lf 35737953542169)) (lf 14899888330) (lf 3211591)) (node (node (lf 12013723795) (lf 8855337975369133785142) (lf 12013723795) (lf 12013723795)) (lf 17181450424) (lf 7047274535) (lf 819744752580083736)) (node (node (lf 99517413531813) (lf 90169080578056) (lf 99517413531813) (lf 99517413531813)) (lf 128107668971721) (lf 131957436268774) (lf 131954482479188)) (node (node (lf 131403384971407) (lf 972867685371379744) (lf 131403384971407) (lf 131403384971407)) (lf 12544308438262711230546) (lf 210014640652350) (lf 1080947480969461784))) (node (node (node (lf 11208302727) (lf 900815588220796974) (lf 11208302727) (lf 11208302727)) (node (lf 106115288703129) (lf 135254426697816) (lf 106115288703129) (lf 106115288703129)) (lf 106389051217826615441096736) (lf 3490133)) (node (node (lf 118207768879239) (lf 8265042170506912530496) (lf 118207768879239) (lf 118207768879239)) (lf 125358017388738) (lf 7584161893) (lf 819749701120606252)) (node (node (lf 8486322024707362447522) (lf 7305739390291907379208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12249052440094493458500) (lf 141303419363537) (lf 7527046284777389129752)) (node (node (lf 8929043885775664726162) (lf 140749836845088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804250415303) (lf 3178761) (lf 864783493069537320))) (node (node (node (lf 110512261111943) (lf 7084369478396991160372) (lf 110512261111943) (lf 110512261111943)) (node (lf 11584834534455200006170) (lf 9076897063737167347768) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925349) (lf 3539297)) (node (node (lf 10268893321) (lf 918844280381472840) (lf 10268893321) (lf 10268893321)) (lf 48933166964805) (lf 15906726091) (lf 864791194952532022)) (node (node (lf 128105521160359) (lf 1153035862943596552) (lf 128105521160359) (lf 128105521160359)) (lf 100949364644900102929432590) (lf 134706416615604) (lf 6715425574329711493144)) (node (node (lf 65424767508503) (lf 108862657576996) (lf 65424767508503) (lf 65424767508503)) (lf 48934106603545) (lf 3162407) (lf 7379508371979579588652))) (node (node (node (lf 11745222795) (lf 1080962874132250676) (lf 11745222795) (lf 11745222795)) (node (lf 12953575599) (lf 9076870049835984470086) (lf 12953575599) (lf 12953575599)) (lf 7852630117) (lf 3408249)) (node (node (lf 6509830169) (lf 131948912214094) (lf 6509830169) (lf 6509830169)) (lf 48933703852041) (lf 132507057823917) (lf 1008911880586788928)) (node (node (lf 15772016811) (lf 8781587005880947834894) (lf 15772016811) (lf 15772016811)) (lf 7584096337) (lf 7986815065) (lf 7527136356769936703512)) (node (node (lf 7010591510958326464662) (lf 8560118003799113007142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709622395033) (lf 3391803) (lf 918828887218683948)))) (node (node (node (node (lf 2483101701) (lf 7527091332868290822190) (lf 2483101701) (lf 2483101701)) (node (lf 3825639449) (lf 127556637229126) (lf 3825639449) (lf 3825639449)) (lf 1826911) (lf 3375437)) (node (node (lf 1482899) (lf 100061195911222) (lf 1482899) (lf 1482899)) (lf 1630403) (lf 6912794663) (lf 918841536568459288)) (node (node (lf 1026919682362613922) (lf 6789149491433807593480) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8560262142083443769540) (lf 131407344877742) (lf 1080987068958376032)) (node (node (lf 1071952929991475342) (lf 12348489760) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 65426915254343) (lf 17248952545) (lf 8265105198911463276568))) (node (node (node (lf 13355835527) (lf 918829987132964910) (lf 13355835527) (lf 13355835527)) (node (lf 864792845495992472) (lf 134156391448686) (lf 864792845495992472) (lf 864792845495992472)) (lf 12986944727638820388896) (lf 3490135)) (node (node (lf 12282159239) (lf 7896125303430559924288) (lf 12282159239) (lf 12282159239)) (lf 98530627489893313900199942) (lf 108807456308923179341512744) (lf 864786796906020910)) (node (node (lf 31338833174565) (lf 7969876220142187741192) (lf 31338833174565) (lf 31338833174565)) (lf 15906480331) (lf 141303419314385) (lf 8264916047727113371672)) (node (node (lf 11363716799950966136882) (lf 972891874627551264) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 118211661586583) (lf 3326217) (lf 1008898681950814248))) (node (node (node (lf 109962438312073) (lf 7527136372163099492404) (lf 109962438312073) (lf 109962438312073)) (node (lf 12752142506) (lf 8560181070686570725444) (lf 12752142506) (lf 12752142506)) (lf 1925351) (lf 3309929)) (node (node (lf 119309428007063) (lf 8265105225299742343240) (lf 119309428007063) (lf 119309428007063)) (lf 57729796874311) (lf 15772246187) (lf 963877534855512118)) (node (node (lf 828755251310133384) (lf 9076870015751124008968) (lf 828755251310133384) (lf 828755251310133384)) (lf 5436465229) (lf 974903) (lf 810731501447970840)) (node (node (lf 93696104730989123407855654) (lf 129753378816036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973401673) (lf 3375405) (lf 8264952087519248678956))) (node (node (node (lf 5435940873) (lf 8855401024664405458996) (lf 5435940873) (lf 5435940873)) (node (lf 1564847) (lf 9076843033735778336848) (lf 1564847) (lf 1564847)) (lf 6778560549) (lf 3539321)) (node (node (lf 303139) (lf 1008923970718318676) (lf 303139) (lf 303139)) (lf 119311039013063) (lf 15906676909) (lf 109964249694280)) (node (node (lf 1351139265865949226) (lf 972859988789952534) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 132506252353741) (lf 7852597305) (lf 8265006119719660945432)) (node (node (lf 9076653869361651826838) (lf 114361557975096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1008925627905540248) (lf 3408193) (lf 963864884029276204)))) (node (node (node (node (lf 1543577607) (lf 8855256906177794457646) (lf 1543577607) (lf 1543577607)) (node (lf 3825541145) (lf 118761215164496) (lf 3825541145) (lf 3825541145)) (lf 6376054863) (lf 3359055)) (node (node (lf 47832447000599) (lf 1080963973643927606) (lf 47832447000599) (lf 47832447000599)) (lf 46734412161093) (lf 15638257831) (lf 1008895936929988632)) (node (node (lf 88859811084653856798556166) (lf 108860778528776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560262142083443769480) (lf 62129722695761) (lf 756688305919426584)) (node (node (lf 1466419) (lf 15570108448) (lf 1466419) (lf 1466419)) (lf 65426780905495) (lf 141303352131776) (lf 8264925063722461151272))) (node (node (node (lf 1122313) (lf 1008901980485697582) (lf 1122313) (lf 1122313)) (node (lf 516157) (lf 7305793459875714990136) (lf 516157) (lf 516157)) (lf 1153045214564909264) (lf 3490139)) (node (node (lf 1253401) (lf 963875879145553984) (lf 1253401) (lf 1253401)) (lf 118210990497927) (lf 132506789159081) (lf 1008913530592428078)) (node (node (lf 57728185999399) (lf 7674737322161552801800) (lf 57728185999399) (lf 57728185999399)) (lf 1062963875027697860) (lf 16577896691) (lf 7084333434206809341976)) (node (node (lf 16443154611) (lf 1071975465952673824) (lf 16443154611) (lf 16443154611)) (lf 8191327264458147414166) (lf 3522833) (lf 8855446054063609479208))) (node (node (node (lf 11476787339) (lf 8265006135112823734324) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 8560262135479863541828) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3285391)) (node (node (lf 119309428007049) (lf 1080976068271784012) (lf 119309428007049) (lf 119309428007049)) (lf 57729259986953) (lf 13429734148749317144620) (lf 900825483422728227)) (node (node (lf 1044936279962468488) (lf 891790796242812942) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 7583965263) (lf 135805189939383) (lf 7379517368183718068248)) (node (node (lf 101717107859607) (lf 17181212708) (lf 101717107859607) (lf 101717107859607)) (lf 53332287332377) (lf 3359023) (lf 8855256905078282829868))) (node (node (node (lf 1225023081257484296) (lf 864791189248278582) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 11806208975238779568160) (lf 9003083083436616695896) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443613413) (lf 3359103)) (node (node (lf 1400995) (lf 114354578259995) (lf 1400995) (lf 1400995)) (lf 119310502125705) (lf 62129856929839) (lf 112163272949836)) (node (node (lf 1433647) (lf 118757322850326) (lf 1433647) (lf 1433647)) (lf 131956429430988) (lf 1693418338862825528) (lf 918817892102406168)) (node (node (lf 31339772813337) (lf 130854232637496) (lf 31339772813337) (lf 31339772813337)) (lf 761931) (lf 3522881) (lf 8855401020266358947884))))) (node (node (node (node (node (lf 1335431) (lf 810743595673223214) (lf 1335431) (lf 1335431)) (node (lf 31339772715033) (lf 118760409858116) (lf 31339772715033) (lf 31339772715033)) (lf 1827027) (lf 3260741)) (node (node (lf 1237139) (lf 900819986267308086) (lf 1237139) (lf 1237139)) (lf 12953567416) (lf 15369543845) (lf 3506559)) (node (node (lf 88255274414894044227608610) (lf 9127067656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 128107668906181) (lf 7449731119) (lf 131954482479182)) (node (node (lf 11142328850567594852366) (lf 9076770944255903072278) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 14430134419) (lf 2097388) (lf 83568521494552))) (node (node (node (lf 4765048839) (lf 7896071250339426730030) (lf 4765048839) (lf 4765048839)) (node (lf 106115288719513) (lf 127557845188696) (lf 106115288719513) (lf 106115288719513)) (lf 1827031) (lf 3244369)) (node (node (lf 12282175639) (lf 900825483825446976) (lf 12282175639) (lf 12282175639)) (lf 112163609419970) (lf 15503777959) (lf 819747502097350696)) (node (node (lf 100617059360903) (lf 135249057988616) (lf 100617059360903) (lf 100617059360903)) (lf 1053954476615417994) (lf 132507192107217) (lf 6715389545532692463640)) (node (node (lf 12282388627) (lf 2097184) (lf 12282388627) (lf 12282388627)) (lf 119311441748119) (lf 3514795) (lf 8264961092519480180776))) (node (node (node (lf 79791760605869319544422404) (lf 8265105211006091182126) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 516139) (lf 9076734934150581715000) (lf 516139) (lf 516139)) (lf 876645) (lf 3473761)) (node (node (lf 48930482233353) (lf 8265105220901695832128) (lf 48930482233353) (lf 48930482233353)) (lf 1035945575395639430) (lf 1080992018976014504) (lf 963877534721294388)) (node (node (lf 57728185999369) (lf 8560226073697495678984) (lf 57728185999369) (lf 57728185999369)) (lf 100949364644900102929465414) (lf 7852433461) (lf 7895990173451506008088)) (node (node (lf 1499191) (lf 8560036937906308562980) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 3178789) (lf 7895990184446622285868))) (node (node (node (lf 13691617418) (lf 98961684283444) (lf 13691617418) (lf 13691617418)) (node (lf 516151) (lf 8560262136579375169606) (lf 516151) (lf 516151)) (lf 8929278100447367282850) (lf 3391859)) (node (node (lf 14899724430) (lf 8855446073854818779212) (lf 14899724430) (lf 14899724430)) (lf 48933166948361) (lf 15906726061) (lf 105564055699520)) (node (node (lf 11611234443) (lf 118756785979406) (lf 11611234443) (lf 11611234443)) (lf 62128917192777) (lf 135805122822326) (lf 8264961083723387158552)) (node (node (lf 135801968418967) (lf 127554489745446) (lf 135801968418967) (lf 135801968418967)) (lf 123709622509769) (lf 3424565) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597579) (lf 8855247898978539700270) (lf 1597579) (lf 1597579)) (node (lf 4362543157) (lf 17181474884) (lf 4362543157) (lf 4362543157)) (lf 6510321749) (lf 3227975)) (node (node (lf 14161207443) (lf 918834384776822838) (lf 14161207443) (lf 14161207443)) (lf 565315) (lf 7449927751) (lf 878301993096364056)) (node (node (lf 125905692598437) (lf 6789140484234552836104) (lf 125905692598437) (lf 125905692598437)) (lf 119311039013001) (lf 1080995317913796782) (lf 1008923977362178134)) (node (node (lf 131403384938639) (lf 11140382752) (lf 131403384938639) (lf 131403384938639)) (lf 12544308436063486623812) (lf 210014640521278) (lf 963853888913047576))) (node (node (node (lf 13355786375) (lf 8265042160611307880494) (lf 13355786375) (lf 13355786375)) (node (lf 106115288604825) (lf 17181638744) (lf 106115288604825) (lf 106115288604825)) (lf 12986944728738600517664) (lf 3359063)) (node (node (lf 118209782161559) (lf 8855337980866691924032) (lf 118209782161559) (lf 118209782161559)) (lf 1630279) (lf 7584161865) (lf 864785697394393132)) (node (node (lf 8486285992611741450374) (lf 8560117987306438590472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12249124504285802504266) (lf 141303419347177) (lf 774702704026288152)) (node (node (lf 1482805) (lf 972885277557686304) (lf 1482805) (lf 1482805)) (lf 119311441649815) (lf 3211529) (lf 7896071247040891846696))) (node (node (node (lf 110512261243017) (lf 8264961099116549947444) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564851) (lf 1153056756886061112) (lf 1564851) (lf 1564851)) (lf 1990885) (lf 3162467)) (node (node (lf 12416393367) (lf 963880277192065096) (lf 12416393367) (lf 12416393367)) (lf 57729259987013) (lf 15906726059) (lf 878307492667850806)) (node (node (lf 128104447402121) (lf 8560262102494514708488) (lf 128104447402121) (lf 128104447402121)) (lf 1712209) (lf 2023543) (lf 7084360455804573614104)) (node (node (lf 65424633258023) (lf 114360215797796) (lf 65424633258023) (lf 65424633258023)) (lf 53332287348809) (lf 3309863) (lf 810742496161595436))) (node (node (node (lf 11745222791) (lf 1008905279020630068) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 8560262142076933308496) (lf 1581247) (lf 1581247)) (lf 7315693637) (lf 3424633)) (node (node (lf 53330676293657) (lf 1008923970718318670) (lf 53330676293657) (lf 53330676293657)) (lf 57729796874249) (lf 16175177933) (lf 1008913531800387648)) (node (node (lf 8633859947400709554314) (lf 9076734911060837531662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 101553901350691461298487368) (lf 7986815033) (lf 864774696573861912)) (node (node (lf 9076653869361651925158) (lf 9076870032243798425638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123159866687688) (lf 3506491) (lf 918828887621337132)))) (node (node (node (node (lf 4630585349) (lf 819750795330633774) (lf 4630585349) (lf 4630585349)) (node (lf 35737953443865) (lf 130855172161606) (lf 35737953443865) (lf 35737953443865)) (lf 6510338135) (lf 3391821)) (node (node (lf 1482905) (lf 1008906378532208694) (lf 1482905) (lf 1482905)) (lf 1663171) (lf 16040927463) (lf 107212584894488)) (node (node (lf 1026919682631049378) (lf 8560036922513145774088) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7969930299079227113608) (lf 1974385) (lf 6641584554839210524696)) (node (node (lf 1071961176664260750) (lf 13153894432) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 48934106488855) (lf 17248952513) (lf 8855401009271242670104))) (node (node (node (lf 11208417415) (lf 8855355985369596788782) (lf 11208417415) (lf 11208417415)) (node (lf 833265998702641304) (lf 135255903092846) (lf 833265998702641304) (lf 833265998702641304)) (lf 141302345490649) (lf 3277145)) (node (node (lf 14429642887) (lf 8265060184905422045248) (lf 14429642887) (lf 14429642887)) (lf 98531217785703672605851654) (lf 132506789404873) (lf 95668451000366)) (node (node (lf 22542605918217) (lf 8560172030501967134728) (lf 22542605918217) (lf 22542605918217)) (lf 14027432133) (lf 1085498367919587536) (lf 8855211858086892765208)) (node (node (lf 11363716799950966136868) (lf 1071971067906097184) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 135804116164759) (lf 3375377) (lf 963862685006069800))) (node (node (node (lf 1171595) (lf 864790089736650804) (lf 1171595) (lf 1171595)) (node (lf 4362575925) (lf 9076689904751377694788) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 3178861)) (node (node (lf 12416393353) (lf 112155823816780) (lf 12416393353) (lf 12416393353)) (lf 44535120453641) (lf 1071986469458493610) (lf 1008906383028650038)) (node (node (lf 1044936279962468516) (lf 738668406630514702) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 53331750412361) (lf 7986667575) (lf 8264952076524132401176)) (node (node (lf 93696104730989123407855638) (lf 130852890460196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973401625) (lf 3391789) (lf 7379517379178834346028))) (node (node (node (lf 5436088335) (lf 8855446060660679245876) (lf 5436088335) (lf 5436088335)) (node (lf 1581121) (lf 1153049061915164752) (lf 1581121) (lf 1581121)) (lf 15906709733) (lf 3187075)) (node (node (lf 319523) (lf 1080987063388209236) (lf 319523) (lf 319523)) (lf 128107132035271) (lf 15906480301) (lf 963880284506996808)) (node (node (lf 15906218155) (lf 90170020102166) (lf 15906218155) (lf 15906218155)) (lf 132506252353737) (lf 7852466233) (lf 8855301930079440338968)) (node (node (lf 9076653868811560468630) (lf 118759604551736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123159866572952) (lf 3440961) (lf 1008900880974069804)))) (node (node (node (node (lf 2617319431) (lf 7379562416274619760686) (lf 2617319431) (lf 2617319431)) (node (lf 106115288719541) (lf 127557308317776) (lf 106115288719541) (lf 106115288719541)) (lf 778327) (lf 3457359)) (node (node (lf 10268893331) (lf 8265105215404137693238) (lf 10268893331) (lf 10268893331)) (lf 97926681115943860034904130) (lf 16577847527) (lf 1008913529116033048)) (node (node (lf 88859811120682653817520134) (lf 114358336749576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 7895963151853741735960)) (node (node (lf 3691421747) (lf 15838576672) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215151174) (lf 3187075) (lf 6715425583125804515368))) (node (node (node (lf 1677795333) (lf 1080959575597367342) (lf 1677795333) (lf 1677795333)) (node (lf 499763) (lf 8560172056890246201400) (lf 499763) (lf 499763)) (lf 123709958062288) (lf 3318163)) (node (node (lf 18143619768329) (lf 1008911876090347584) (lf 18143619768329) (lf 18143619768329)) (lf 1035945575462789314) (lf 1080992019110461640) (lf 1080959579020197934)) (node (node (lf 57727112241161) (lf 7969885227341442498568) (lf 57727112241161) (lf 57727112241161)) (lf 61028331806791) (lf 16443662547) (lf 7379481339386699038744)) (node (node (lf 12416622757) (lf 1108004263508508704) (lf 12416622757) (lf 12416622757)) (lf 9076798002144061571222) (lf 3424537) (lf 6641611587432091074604))) (node (node (node (lf 13624270987) (lf 8855301945472603127860) (lf 13624270987) (lf 13624270987)) (node (lf 4362592311) (lf 9076770969544670511172) (lf 4362592311) (lf 4362592311)) (lf 1925315) (lf 3375473)) (node (node (lf 972878684850667656) (lf 963882476215369804) (lf 972878684850667656) (lf 972878684850667656)) (lf 48933703852101) (lf 13429734148749316948012) (lf 900825483422752832)) (node (node (lf 1044936279962452104) (lf 1107963581577822222) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 5436448841) (lf 135805928259798) (lf 7527091320773662916632)) (node (node (lf 135802102669479) (lf 8560118002699601379364) (lf 135802102669479) (lf 135802102669479)) (lf 5973385241) (lf 3457327) (lf 7379562415175108132908))) (node (node (node (lf 149538950201352) (lf 864791189650931766) (lf 149538950201352) (lf 149538950201352)) (node (lf 1441187619047702560) (lf 9076870059731589120088) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15906676933) (lf 3383707)) (node (node (lf 1466531) (lf 118753161642011) (lf 1466531) (lf 1466531)) (lf 128106595147913) (lf 7584211023) (lf 1080976073842098252)) (node (node (lf 61026049777679) (lf 130851950936086) (lf 61026049777679) (lf 61026049777679)) (lf 131956429430984) (lf 1693418338862694456) (lf 918817892505059352)) (node (node (lf 3825655861) (lf 134152767569976) (lf 3825655861) (lf 3825655861)) (lf 761883) (lf 3547567) (lf 8855446056262632734764))))))
set_option maxRecDepth 524288 in
private def p18511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e0d7809896b300b40a581308ba317c42e84b57893e157a5aac05f00e12b8620d8ae0959703ec0f58aca880f101c25a4b5388160f12098c0fb02612c962518b2496a3190c315c67b0c55077e25281df15a12d3e55c840d011e0e22151c28f0545047e07b811e969b00d45634b078a7a120c5834131894a04c233cc603008d0ece1dc83b285870a5401782c280ab037402a46598cf21962183c47b060d17ae33f85eb04992d2e13a80e0969309bc0704b4781b2014a5a2c53d0ac12d0e14a849b05fe0b0a57dc4790a522bea5a0c42704de039a155c29305552cfe23c8b3d8932130259ac29316692cee0dd8254892703dc2494b3983b2095259bc17d00e1173e2e78610966b0cec15443b387661032558c021156107a62a0825483cb07940f48254960f07042a6449389262c1a098c1df02612b4e0678ad2860f0a4c183467782da0952301c6770c052cce00b83c2966314f42af4b2f81ee125408f414d893a0532183c30705552ac61488491072a0ae22e7c63f0b9d11ce204833c8757127c558845d0a1d0e9e1d583a70819101e57a865087870a3c239838b05450f061e08407078522a601d88a895fb120c57e45c78526171a2d9c63f0b6507d6251802f058907ce0f9824f03e92cb607b848d0046047a15fc295057d01560a9831300a92cae01a82c29653108c21f4b278152109c1df4b25875a0afa591c30308f612fa089c0f902252c8610e82190e9d2c7e220830f08852c761bb859508852c6e58d878d06aa1e1258dc36506ba1df258cc161030d2c5e0f581e102ad2c5621280e6961f09c40f648db86ba0db41b288da8baf2c3c2eb4b138a7a2ac2588c0870131159e02b80668ac7158c22b8566961f19ec3404b0d83ae1a0c2f4c6710bd12c2e2a98a2c96130a4c24182ac95b3109421f4a3395b228ca0b3c0fd02ce004a583c1cb023d2c1613682869607001c23342b785220ada580c1a104a919de33c85ae8c4b2bd4312460b8c1619dc2d6467d8cfa19fc3144aff82ca064257ec29306120aaa57dc49709812be6105821b10f12bde130827a8cdf15fc2d1c5a30cdd0a8614782a085670a441594af58cee182a084c0f502112bce24b84be95e3039413a851095df0c84208832c8b9b09cc2e64ae995d210ba576c5530b152bae2188ae984fe2b9e324864b0bf52b962c285870a7a11f4233433380b60ccc0334ae3876e1032163c039058d2b86218859115bf2a543204add8c8a16fe33885be858f0a541dd84a3058d2b6e1dd8ad69467289c4fc857114652b6656c89f70ade28b256cc5790ada28020a6c0fb03ba05340984ad783d62b4256ac479098129d62518a738a7a291e0f08564948b06a412a4a4394e6290c522856d148d29ce5398a6f0ae229d2539c5790ade29ca569c0870175121e24382a88b9319e42e44ad18a7a1592567c49b1599197604482548c6f197431b42c1852a0b02566c295058522a614a8acc8c3f22a430f44cb89961432566c4a705852b2e252813095930dc421f4ac7852a0b1a30ec67f0c39196e334865a958b19e4301462f8cfe18ba2d2c5a50c3d2b0e33d85d68c6b192c31a46338b4618ca3f5c6030cf2194a255c43909561fac5604a31896228c2560c0e501ce00c455fc05700e12af6258810313a52aee25880411245197e32f851e957314fc2064ab782ca064a263c499097d1316262844b098d2ad622b845d0a192ace225844d0a192a6e2108a9a9563127c2b04aaf89fe2aa4290c5210cbf19f433f865e955b01044834aab8a3e198e2d286629553108427f858a954f08bc1434aa5845a0a1a3f5c4ab08721b74457833300c6103404587eb00252a6612c8812951f094c0cd48af81fa03fc12a485384fa2a2c2c8481389fe2a3a2ddc4f70b11169e2fd80810b4e16ea3f5c06f01cd1b7e2fa85e58cf6179236ec29705321032333c3cb07060e3232bc1a10bfb059412a45cd814e03922e3c483055516ae2e385a18cee1732255c37506e210ec1a785a104ba0ca4255827304ea16ac469888d040a108428985fc8b5714442d5882d110e14042aa82050a2616322d5c4ff084216444de867d0b5617cc32f82810af21482327c58f0a272a2c14045118a22115428945fd84ba16442c785070aaa20c4138888c895712ac13788ae895709bc13984ab10f11686139837106ea09bc12e85a1115e234c446820504ea20c403284210a0e1fac2c882590bc71a2413d85a98b5217f22d0c37104ba1684443827510260194035850308421f5c2c881611541177e2d485e28b430dc41a7826f10a609d412e83290956081413d85f30b5619f412e853b105a167e28085550b1914ee27f84210aaa162a255c25d114e1b7436f8275103e01ac28184210aaa164433e86810d0a16ac2d085a50cbe199c2ef861f0a3e14840c3834b09b211a4255816102c6092c201858909c2151432b853b0893167c327844890a710ec1b8885291531994342485386722a6412c825b10a6025c2c4876b1152070410583df13ed2a6603287df01d6095c54c4aa38b222a860c38a9f8d0a2a7633285de953713fc2c84a9980ca1cac04b87cc8bbb19fc2ee4a97810e004a54ac67f0cf92a4e1fe834a952308ac1434a8f84c610842c88a8d84fe2a2e33e867f0be52a261ac8a87883210c221ac45d089a1624141c0970a990a06141823d050110ce21a83f90865) (ReplayFast.packedGroup 6 0x4aa60ec06511cd306e1be88db1449306602e816e837305ec0dc8254981f0d545de432382d20c8a2f8c5a904fd176e1398254865f05d419785f10bb504460888bf982ca05ea284c5090a16119a5cac269172915f6133857c880f0b542034ba984d22ea215bc021056d2f9e1a88bf896ff10845f34957811a255a5b9c26716fd2db600c8b6c9667009c5b94ad785ce2cca1d8c3b115ad2c9614a8b24981b09bc58a44818902303a0dec1bd1819305e1378be8836706cc0b94b0f82422c3a5bfc41f16fd2f4620f82630aa62f442004c1584b209e22f5c41b085d048e091850b156d100610d8280839f2a542c8858d0802073c2f54c1381de0f4c219428b8b2e0a2a5cbc42f15be163a5bbc27116ed065e0c9819700ae2e5a27bc4f70b0d30461cd85ec981f05e408b4c0d81122dba5adc5c916b5302e0158087019a02ea084c01908ea0422581c0091605302623582a0980711dc6014c07819a0142152c483054916ae2d58108856f0b4415b4c058bea09e2601c52f09810a9618082a48997149424f84ca816f008415c40b3816602dc0094c0187ee0f025ffc1c303312ff60b5819697f70a4c14b833c97f310445de44e589d613942334bf78a92152c2334bf588362eac56f842e97e701040424be782c201ac5f34bf184e6109c05c80e488af115c225854c96130ab458484eb0b112fbe18f831709362b1a5f6c273014e03825f5c4270152038a5f4c427015203925f3c2690a0e2a8a5f2c273016a03825f1c43314c302042dec5bd0c99296e137859c94b329644a382d114c9254e17182e112a524ee52d893b05de29825f0c12103292f7e1c183cd07192f7612c85e68333121408b4195833209440ca4bdb89de0cf25ecc38308092e7605680de9703163c5c08b9c97af0d4c5dc4b9d841e2e721d1c553074518e62a983830642104c31c858e97ab0ce42c34bd38a0e061a5e8ca8b0b1d10fe21183e9087d2f3e2838aa10b252f360ce8254954f09b45534bcb8b320a2a5e4c9fb0b0627fa5e3c25b0206084c0db45df830e177c1a54b7188fa2dc427c4bc58afe2e042c741b3849606ca5e1c5dd030d2f0620783db08552eee24284810b1119be2a982150cde19122f3c16102e917662758333170d091612c8bbb0bea09ec123824502ea06d42f385d897772b0c2f28bba977f09140da4bbd86420cba1d1c38307960e8a5ddc175049606d25dcc26309fe2e3e2108b8e976f153c0fb4bb5824e2c3a117c41f045d2ece2a98bb184c6163a5aec26b16b918d631a83a2975f089414346738c5a19ca5d6ca951757106c5bd467d87060f2c2a9838d0cfa163a5d4c5010b21049609281ec974f0184048801289431284096457d8aaa163c5c0857c974b04dc4f346758b5219d25d1c595172508be2a9858e809308bc02480de974304345cf858302f52e7e08681c4973b151c2bf48898aa615544444b9b88460fa42204b9986420d2a5cbc03300252e562808b8e972713c42c34b918c5a10aa5c7c65f0b212e3621285cc97170f442194b8988420c8430f4b87957215325c2c5070b21187e2c8861f06952e0e2bf8b818b461a0a31cc6390d0d2dfe2ac858e96fb10845bdc2670aaa163a2efc5df0c4518d631a868696f309ac10f828696ef04840c84b7580720b02305c01f05b61254023860b05710b1617f82c4952f00c454b4b73892a047233cc08903590f0e33c83c296e311742a64b5b88ea2d6a5b7c5410359146e269816e889b005c02343a988ba11342a643a587520e9420644078912146c19f8406855311ec18182a896db11d415044d789362db2191c32309ad2db617b8b2a96d700b40284b6986260dfa203c407056d2d9e15087eb09692d96242811496c702840b34b6184da2a425afc02b01a601425a1c02f16852d6e00c8b5b02152cde59b811c95af129456b4b5d844e0a1a576c25502ee133e2678aec96af10bc2f68642969f146c4eb416d82da119a579c5530f112bbe4e4856f13b52bb602c816e956709bc145452387c20f443cb4497892e11dc29184c092af076405d467f8a7a2d5a1ccc9d10732276a33dc67b139e01dc4c5467b939e18ec4ab467189322cc231ec63d1391181631386048cd3109407142c5805e0b12332c25303ed192e24582b68c9311ac25a45cf8b9e2cba31fcab315e518f64e9813d138518ee03b8960858b126c16245ff8dba2d3a154c29305510a7e20f8aec820f0d4457740f581ea041a085c0f502150a3e147829e85730a4415c411d81ee047215ac291056916f62ff85bc8c73192c31d462d8c961922310c64b0c59186e32586208be3192c30d45c18c9617022dac5f10b69184631f86108c33199430c45d38cca174a2dcc6650b71179e33885e68bdb19ec2f6424d8cf6093230bc67b0c2d101633f84048c4f19a431345c58cd21712202c639080918ee31e84048bdb18ec202424d8bda0932597c027165d2ac616d8ab096570a54595416f81fa05ba097c0fb025d04b607d812c864f0a5c193411781f2045a08ac0f9022904ae07d812a854f0a4c15342ad85260ab2162c295058906b607f81ac87130a641c442a585260a92565c0371595053601b814c890f0a4c24342a9866e0aa20c7c18f0a21027e04f801294eb0eec53a45ef805e2b1a1d6c405049a17bc31e41f585fa0a541d681f4966b11fc59a465784e2195a2f7c64b0bdd)) (q (ReplayFast.packedGroup 6 0x684138825502d6019c0a881f9043e07040e28b7a82a3028407a819504e2068412a816b00ce025433b88af06862c3c0908b7903de0eac0a881c50b39054613881a1024207bc5878bff0b3a160c58b81510a6a2fea1d5c095012e16145ff83ab0dde111c4d643ab95ca004c24c802b02b50d0e0ca809716f224520cac097032a0d0c2e58b7a8687065404b80f504ea02841a1822b038206ec4c7858904aa241c0b583ab099e30840334b8f8c0a0a220cac09701ea02845ad85cb032a30fa556c55515590216441808511952dee2ce8b5f8c0a26b20cac9950c0a07042c481c50a4a14cc2b38195133225640a5807580ea241a5adc26d05152aee1318a9a82eb2b0c0ba464f84be1554210864e82a306840098bf7093e0542550c00300cd293e2b18a4e932f1554557498f84ea263a47dc71509fe1c122e5c8fb0b95263e028806f0056038248ac167132923ee61e8c448b9730f44414343960a03d2042c267025622fa03dc085068601ea267cc410f150eae3cc80410f790b16131842104fa2a2c5bd41f1816a2ed20edc0fd01f6064a0a8c127176a00c40ca412b89fe0d745c740b1816a02c400940f5814203d409581a1043e18140e085891346133c12a81db0b3a26942978569133904ae07a812b134e16740508151038207142c485670a66256403a899882a303d40f8812b012e269c2ce85170266241c0a5815102a6263c4c5899d091a070404a81c50b122c24299899713320b843248b5b0ca507c6095809703e104ae07a822d045623ec142859716be241c2e5812b07561e9a095c12b0589172e2e5874891f703d4302c1c10b09146e02e851a88ab18141b741f1847203d20b9c3df11e905be3ba83d7118d03d6050809501ea06841398bf1115e095426780590b1205bc2a4845f08aa004c2af80b503e103d65508097188624541348161157609645d08c3d0be617d42fb88fb152a168c0b9854504d22dfc07a8896922b24544144aa1812e02846218aa10f912e961c3840c954302843f38aa10e692e8612c827e973f1f9c55dcb7f117d2a8613187f708022a2c0e74a3184d201ac283842106aa0c842ef412584e604924f3c1a10bb505ce56181730499248e1aa8080922f10845e74915986e26520e2c4ef0b11052613485dd029105ce0ce81c502e5244e134806b17a5242e280826915422ea2475c32b16d9196e13481878a02061a2e5c0410f39167e21380b901d1060608c81808287050c4f3447198320952096c9151216050c48b40a181421624278812d0b09028603280a10b3d111e10d869e825b04b42ce40a18a960ab4050411b86aa01ac04040f5839e155408d857e8143028408684f10b0e145c0998171035e267c4c5899708e203d42e5865b088e137419584c9133214b44d0461f8b3a161a050c0a109e2167e09684de81430284250c1c10b1112762aa89a4840f081c4e98ba51245081e489813f028a270a100c4210c3d046e3c583df11d5028605086570142080404b802d025a046c3d88775040e220a016c16500a200a40168190840309d4050411b84022652055c0ab1769028608d80a1132a025c61d416798761ec410e8774823704b44ca82730236025c100411b8f6220a44418167023504b6096822b050e08ac127825117420a32096cc43025a09b40dd85fc825b310c10f812d0f3a1e9c559859707571ef42aa8501134a0eac4d0426584ca167a096cc43043e08b46248b9f0257128408c812d0256307c24e804114622aea5cfcc43173e087c1168c4d058b241c16280410e913136621822d16bd2aee3a48abb1095244e4868139122531261458b9f98860a144d3450d88b2117c2864a318f3214045184b638b2e2e4a55fc4ff117d2ab62a9889e92bb0b3c49e44a5834207b2162c11b155a1d9a158c98f12b205fc4d04169957e0382097c553137d028605082870dde1ec44ca8167034209540b481f1094a04bc0198be482d326540b38037025e12744ce8147120e2d8c6244167823204b460f849d028e2672050c28710521bb437780a1021a055c0b38883034207bc5cf84990a7a11e40b4846682cf0a1c0b38775041626520b3c28710520284086815702aa013c456882917d2231c16288bf00d60ac4613895c81430a1c37787b1023626544c78883027606840f6890700563124050816696bf2d7c62642078082081c4844c5184d208ba627c50711e531360708c4b80520142624c02b00a1311e01580ba988b082c3ba416782ce0952621c26f050d28a65158a270a3228a2092c0b50249310602087b489db107c5d4411189da044261fc2391329138e02183e301950806100821704061e9a100c76704021c8226fc59d134d111e271844709bd2e1626c817489fb0d9447141c5820207120b1c16309fa061a259c4ef0b0d073e2108b84830702b415e83c082d305a412a4149839e060a04fc0a5013d011602284b30291068e0d185fc986b01bc61a4c3d843608143b34c3b8432086c3904c398166039261bc21b0e9130d603680128b8317042fd4c3380c630c604a801282db22bc0b68254985f00d418d4131806604c208dc11b131d30b60868158834b069412a4c2b889e112c2b24c2980a20c62613c029157d309600580ba93770ce44dd4c2186ba3082611c54308cd308619c8998983f241c095898e8bdf0df44cc431f863e17bc18a412b805a) (ReplayFast.packedGroup 6 0x2f6c3774705984a1c1435881af08a2045c22c84631316040c3558bf9122a158424e86d897f31c5422f84590d7a143c28089a08e0b1c54382850d11f60d74032837d136d2f6e13b8a3a96f313c45fc4b1784c62c5a51ec00f1506165c5c98066925724ac16e82e914792c5e12b8b1716f128ee2ce808493ff155451d426b93fe27da0f6c1a1043e09ac0f64bcf86b61c1a57fc363086128be28b837c944f2b7c2154a15852e0a4c5ed443995b210e46114a09809e13024bec97d1425281e1368afe85cb281c50a82d305ca28241498a049413281c50a82d905ca0a4c50482c9189e289a50ac29305ca0a5450142e5944e281c16682e505be0b2414a8a11189e2852513c29505262f3a503c293144e281c62d443d884610f2503ca2f140e0b24627c45908a2313a62ec27517d1281e5138293140d289e14a8a12940f289c1678a0698b728741658a06938f271c16d82f105ce295262cc2cd05b224da62bc2e51281315613a80e698a70a5c14c8425081910e614b829908721032627c535097d313622c8451097d2576174895c988f2a540e74c3f84ea039261cc45908c6157a61bc4370db91bee1ad86fa984b028436547098832105c38046ff87a21c221b0c6ff0df60d8438346ff86a20d6437f4b03960601c24beca2d073a25f2611c4250881259e4b3892100e6266a60ec9b5137215c44d4401980320a8a603c02b180d10161a28404983718740c34c0982a202625ffc5070a02234a57ccaf90eba08143b548eb810e034405d48318a0e226240cc4ff10611136174844c8dab154c40c446d8aa61b52195c46d07160cac147445591d60cac22a418984a606225fec3db081e17aa5fdc50115c10656102819497bb109413780e4979f28bc50d82cd141d2e5e01480528893123c22449ff93fe0e2c4f847138e262ec25c0c103042227225bdc3e108652d2e1378c38957f067c5bd4a8986b213fc54486638a3e198c3234a8b84fa2b9c2194a838b2e12ca520c1fb04f528fe2198ae716f125be10785d6888f095c223494b882e0f4421746f784d21e3a0edc41b17f5073e13481ce832f076c0cb41b384b606ca33ec41f0cf91bd61318b8087b3099c40843cf879e1bdc1e486f4879f0f3c1ec8708920701e403b8902925b252c039896e8677070c2c4414186760502495c92b059e24b24efca3f05a2290249ac9c7126a277c4a747138e261a1a53dc41b176129be20d826315d5298e2198ae70501002e005806693db03e44f6461581e2185252ec26315c1294e14c846308b215841e249c7938e29741688a6693db03f40bd49df859e24fa4e3c2dd05d2294a4e2c411081e22ca3f5c411081e20d2324c6490fd630224acc40f17e925160e081c492232a2c5d84907920e1dc41e988c2920f0f741e487728c4318842fd46fd8822103c37e478f88362e5a38cc9d113ca04dc490447f94c629bc16e8944828311fc156413f87c204fa03ac95900ea266209fc3d107b61e3a09ec719040a1c6a096c141027a04fc09c8145025904f60a08147027a04b209fc90f027e27120a0c907122204d40a0812c922327b409b892e920f277c4e3813b122123de1e883db1185232e2978318806300c401984a48f8308143e047138c5a10c2349c3e107b61dc232fc0031849185607686928baf098c2f1822e8bab118c228854c89ef179c2eb8ba883ab17a40ea422b844a08ac0d6434d82a2311a1a1c6dd184610320b7c15702aa013c25f408582de161c26c808509ee306c03080910e261c5460e88f7013e104c4798bff0c2a18740c3884b186a2d2a0c3c42100d630da042c16f0b0e13642c2808504c6061c0958c3f012e09d44578be90e0a1fdc540825917f9061e04887130e2a1ffc0c3884b150209d461a81bd01c209540b5809e830f05845ee85d50bba0d0a0b7c08504c6269c07587990b0e13644834085810a161c0bb806109b2161455988cb09ee22dc1b286ed0dde05bc44181bd04aa09d432f416f84e602c412a80e1034e30d41be851114f50216559834d010a2acc37686ef02de061c540c091186a2fb20c3c7e7105205840c3416f8b0a2acc4658bf1118e05bc1f88553150614f42af849f157e2a024bfc18b03ed178608187b0869b13642c34187919620a42808269014e2fb45f885cd00d2231c20a81870a2222fc2f0897f06ba2f3c30d839d06991e9e2aa87a697fb098c44b88ef17fa2a7e2f18b72830b2a7c0c2417582ea1982624c0ad0052037a61cc4271871311603288649883095c0da4c3f8a222ed451c4bfd90d607ec44b466580ce159c5fe41938cca064a61ec54f0afd30ee2a98a82986f141c5e94c218016026232fc8cb1052140432f8264983f155c1e5857e981f002c00280708cef303c33b885c981f083c0ff8882956f04841388ab690a7098c429464f840a193a5ffc8f3181e239a5fdc41f084223ba5fbc25716f12f4e1908355069529ee53d8bb5976a212c27f883c976b14046274b7b813a07ba5bcc263088d2c5e2f98b0d952a08ba2d3c5a7050106660cc8156935b13ec0cd491584da2eba483c12b0f1519de102884e8b3f01a428dc2730b3d133e29e84570ac10a2e137828a888f083c13e43ab84be30520c6c18d0a350d0e48988f283df099c2ac8b0d16e506260f18190830b06241238184832b097c13e4151800a014207acb6502f5028605080f5032a))) (q (q (ReplayFast.packedGroup 6 0x228c208836310622b8234cc5f30b572a540e788988013109458a800901c9073600a8137003e16ac08f41c9839a07244f541cb9302072c4bc464b8096004a312c2d506de1894325469780522d1a31ec425162a039430ac0570011180e11d8994803311d41a2860300310b0601a82c08bab240c496455f881e10ba284c535098905060a082ad09061622266c4cd00b60c9a004c009152d13de0048b4a89cb002461840b1801202c204fc009013d11b60048a8088cf00246194463801230d20b6c00902d9065e004819688b300245d3444980121422059c009016510e600484e4880f002457243cd8012119a009c00900250a46148844886c300942034345802a0074023429591520562149c2930a0e13fc424429390761404478428597fe206441640538056033402941ad86b62a1a097c36d15d5045608a871b041e1c5a08ac21504361e82053c0a7022a1ee41e987b6822b0f741e687ba814f1c7439083c90e3d003e12b8a3e8013003c0978c53050a294c1b08295001206b44d94009825e314c1428a53001e025c05386c70e0206b4004825706c204544de833f147d029e0978c53050a003c04b83610012029c58b86c4814f04bc529870906c2002408a840f07920e0c21789bd11fe2d5c3208345152a2dcc5d886d3073a029c4ba400f98a604bc52983ef025e036404b8c53052a0a4c2ea85850b12003c29988ca86c3314c1b043f58aa61bd21b0c28501e2002214ccadf17150026004812f053210e414283610dd2294c37583c9080a1b9214cc3c700120a6437583f5050a0d8437286e9080b154c1cfc41f0706103c2158641152a18bc2c7858b073e092420243f580121bac097845908c6025c2af86c30baa1ba42a98547186e2a1214cca53025f04bc6298284825f1a6414c86dd07ea10a4004845908c6109c2af86eb07e204ba200c36d14c50a661fa829917fa17ac21986fd069e0db450a870c8533106c1fa8641152a2ec45d582990c9a16a420043f5801218521b0c0090d550d5e12b820d04f905de2128442801f1674004c357012e1754004858902ee09bc00743578012314c14283f501da01946298285147a0d84351811508b2118c34b837d09fe1b74213855f06ae1a6a1faca3d0012314c142845908c609bc032836106fa1b7421384f70abe26d44dc83f508da2ebc387450d88362ea214cc54f0aa60a6222fc36d04d22fea0bfc993138205fc4af445192d627ac0bf8a36879f106c57f436787e2266a172ca2717550a5e27f829e801324bc00485890baa12846214009867200220a1c55314fd04e631e8139026a050a0d6c3db0dfd00464a8807312e1003e0d6825480130024172845f08b2114414a84630526003c35c870b01a2036418c84c1154e2c0c5a44009925e314c1428009150603b462982850e0a0454351869709fe2882004c2e500220d9c497829705260cf436e8459052a002423184270abe09bc55982870a5e0c64028822508da26921b3c6dd084e314c14287050e2230e42a989b88023145c62982850e0a145c17281150e1e26dc286801104da2a4404c42e586ce045435c82e50df2314c14286f306b213fc53886dd084e0f3a1b3cc530dba109c1f743578aa629e2172c6b905ca31341ab86d885cb0b940048b4686af314c142835706ce1c1a35cca83125d1a56190868f84d2141c03582008a2b0b5417789308a1b140427f86b8822b1b7408a8425050908ae2ca81b98966019a09cc9e3027227e208ac11511f606e411584110d2a1b82115c8fb022a06e427d86fb0c2a106c52e8ae108621b8436786410d1e146c30e806917a61b920dcca5311f61bf437d811508361a3c21880f10dd2045437d841b11f61a3c37583c90855045622f84590a2a143413788fb001e2acc143852500ce09bc228801108c605940bd8255037208ac08a46958dba1bec47d84fb0836098c2c886870c5a254c34a84110856109c27b495381de2dea499c22716091bee47d83630df51b3e13182670d9d1a3e27d86410c862a5430e85910b16092413186e10dd61b941908c11068d0a6614a82990d1e1a6c21380b9078923ee47d850d052e0a4c499833d0a4a2892499c50d0a5a149c2c348fb869e285428641ad8022118c5ae8aa503591c3e22c8451052a0024149870e8cc7198c219446d8aaa11b238ac95312751c3e2608c288e170a54149831708b2114414a829314120c52382c36d179d1b6614a82930db2296416786ef85ba24ca36cc295052629444ae8a648d972b9c13e469987c20f6c34c46bd897a014a358c06b17a51aae1ad86e48d3f161c1b689ba89ef0f841e8869a850b1c143778285147a0212142c7050dde165c27b87050dde1a7c38584590022118c007809700ce1b2c2ea85470b122d740bb86d90ac206b42aa81ff04aa0a1452644f78e2a1c14377869f08b2114404b80650d961754358811704b61b742c4841509b213dc35e8aa70d551a7e5fc869f0e0a1bbc22c84630dba165c21388fb0a1a1c3c2af83d70aa60fc453f46ab8d56130455e4bf98e0a2acc377470597f21b2c04b870494a70a5421380a917e2294a382c70501d61a7a5fcc6dd082a109c38785530e160f2c37a46678a8e199a382c6dd184a1c145fc85970dde2c5c213870e97f31c140078bdb8b0e12cc4efc4f100cd24be0078066925724ac4ef892e977b0d4c5de47058e0a) (ReplayFast.packedGroup 6 0x50236bcab907991b4e05686d180c6004a23bc47908ee1622366c1610c79171e2e38b350b110e3e2d28685039d09f612b8547071e09f2359c427168209bc35946cb84ea118c07046218aa61882364c0b118151b065a8842a8c4308542bf438f8c420e3a35fc547071d1aee2ca84b28c47010c31146b780c20022220c5950881187e0e3861e8d6b140451046b3800e039230fc5630c3d08061a982008d5f13fc1ae820089730dc4232439180820844065438f871e0fec1c8410f821e12e40af413980d609841ad80f1083204e457581ad04822f0c32046ad88c603a2249c3e10edd11d62a28580875b0f845314221834208840928012849b098c0b0825904990d160d38012856f1a9c1fe868e83a3081410581ff0e9d04d609a84928217109405bc0b101c9006624a8475002e00641a285af0b5a2b142e485a115ea2db4084810b165e2ccc05b82b70826096c0b0819f03a20eb213dc25904f51aa620d84308d4f09a41ad850715c10f3e20883ce8d4b096453746a182c228c234ec0a110c11a66534839d1309093e1278a8e8c2b2a6c1ae8520800f001c30a464b800e192a004c00700111a4600386d28687001c1a144e5800e1392058c0070161027e003809e88db001c2364467800e119a231c00708c5112600384488167001c0594439800e10e222cc00708b1101e0038406879b001c1e64013800e004a0f4c1e90b091a36208868b84ae29ba31ec2691545188e07585c08c3f155c4d245f187c22ba22efc103036d16660b0865a8a1f24ec38a8a7705d2253227cc553134913a630b86610a3d133613a825488cb0f9c5944461893600e4563445d88ba13e21d6c383083a0c841d64227844e158a1e1c01705ce0f0a07ec20f01f9116e20d8bb288a70b6c62c432b85c225720c4c24f03110b7e16f832a88a307f455f43f9915e18f2191c33509990ac627483228507197c03341cb84d2245a0dcc9bb0b0d04e613083f907fa0d2c2ef8623048217c207ec6cb085d003626c861e800f22bc13986dd01fa22bc00386c1001a1a0413a86b5039e1b8a003c6dd01fa1b3400386ed012e1a4434980ed039500362f281b90a8a03f400682830562019c4f680070dba03f43768139115d0ac636e80fd03721514366819f05610a0e36e86cd033e0a0c158c0650d5e096c0ff81b48507003415841b9801a16240dc81c513bd06e607e86dd115e001c376858902731364378836d04ea04e207ec8af000e03f434e80f104ea09cc04b86c90d761b5c12b81fb15ee1bcc2f940fd837203f2115c1fb033e310207ec00708b6119407e8561093a1b5a0dcc22b0372003414182b180ce13c44f6428380ca03f414186b30d5a2dfc3684283840a144c5d5422b84ea22ba0dcc9a7115e001c52d417f80ca17ba09cc6b50de203ee20d8b94800f003400380f9974608aa003c8af04ea001c006807108ca116c45782730ac2118428780f9037203ec09c86990d421afc075817e8273119422d88af04e6158407c84610a1e03ec09c868b0df2114209cc1b901f222bc139845b0d1a1184287825d01d60a042f98a9505622a6c35b40f988b6114c07d846501f2025c1418b8d0ac216640b784c102721a9435486a70a8e27fa2ccc0cf0db509e64888278837306e42cc8595115e118422d846504e609d436685610a1e1bf42aa8a368db3070411a41b98b0a114c23281b9051a18142a641b98372161c26c88af04ba1b62141c45308ca0a0a37ec6f10a021ad236cc6d90de106e62ca81b88d33155434c42b182fa001c006807101f60ac237dcbad0be51a3610d82050d191be62aa868c8d3b03ac078869c8de71c0c62386ba8dd70f845fa455f87b6157a374c3dd0abd1b9e2bf86750501074e18b81530629072e4ac86e683931ba40e481cb12f507260e981c913c51ba650081c913011b965a28a008dc30b845b346dd84de22ba36dc425000e003433480e504ea01c20f7c09b03dd1b6609586e2837300345d181b88d8b26fc1ce8974849b093460245db86e22b6207fc6c5050103f607e80ff0bb51b4e138816504aa069c03080128d9f0d4c5cc46c386da0d6c3c646b998b224c234dc525032d18661378bca89ef09d458a432d8d32228c27b888501e213dc442832d0fba096434c88a3113210641ad826315d6103c44e432d91321a64451806506fa0d6c4cc400984ea002203ec32106aa16e430c85a500fa0cb41a4803d05360abc18d469991321a6c27b88850db618f413a881d16fe1a643ee46a384ae25ba2dec5470cf916ae2de808289ef1b6c36188a309ee207435185ab0c8113de27b86b9114113de36d8b4100da13da35cc6db0d9e1ae4451861517b91ae644c86b911391b3e44c889d181a228c35cc35b080b0f2420246a3913a1ae43b486db07ba1a8c449806309ee03b445086c7882e157a351c6c70d721da41ee840f0d4610aa35ccc17113a228420783c9082e1b3c32186b908551b3e315889d182e22841e4840f113a305c4508383012e21442a3838c8d8f106444c46c595ce10ba361cbdd0c2a303235cc35b11311aae5a8838c8d470d4444c45c18196170413e469b80ca1f7444c8b7f103a1b6c13a863c8d33224c34c88a301e21a6a34cc8930d320d5444c469980c2098c44986db0d3203ac3b4809f0cd22264034850717111a6644982630d461a6413f46a3848228c444c469b84c6)) (q (ReplayFast.packedGroup 6 0x2a0c2cb8b6317b6159c550828900b22d2412a81d915a500de01b80f90df21eda07cc07b006e186409a80f90ace2a841be88851692158c0688ad3183904d6380889111f100de03d816d00c618641f8832901f204d404c80a10e0204fc4da837f06720cdc164833b006d04d603d826f0c32001404381690e0a1bc201bc61907e2028427284a1027e006c4d58be3135e26340348b6d16922f9430080370ac616844c88135134905b607c810180f609bc2b3806716920164141825503b20a1a07cc07b0c3201941be8101114603e2080c81d109223c41c788e481f3019430c83f101f223e43808523136903e627e899880f701ec0b6806301f204040b6806300f605fc04686fd0ac610941498511146e228436a87db119603ac0d18091013e22742e386d10cd21c845058029006a28844928a1717aa0b4425541a396fe1e220b6c07b020205fc04686fd02da159c14985110cd225a46058073124905fe03d8ba30202019404686fd00c205fc07582930a22068c51c808d084a160c0d5843501220c9c55c8389081906ae40c87808347158c5d18585146a28dc0d1843b0ad628aa0d1c563146e28844508365106105fe04681a2820301ec08086bb00f604040b6c5951746308c37f856701a219a2088c5470b01040603d87b7011b09d41fc407d811a064203dc17f00fa231c03d88fb0202019437c869f0ff5040604b887311ea02445848715108e09d4451846d0d96019c44f80cf01a201640fd825516de09aa03dc07d118e05fc0d588ef03b609f4423826302221fec27780a110e6095c2c486f90a8a1e5414e820f0c9e17d42fc8853113e2b0c2f285b900f606cc01e80430082040446a87bb097a05b213ec0a110e6095c37941ab80fa231c47188ef071e211c1aa80a110e6095c0ed820f17ee193c42985f9113e13ec2dc846d01021e540348bf317c21eea08dc20d07be09f203ec17f00fa2364078811b00ca1be43f288bd16fe209a08dc091012e22d445e838f104e228c13a846d00ce016412a8b6f020f16142c485250cc901f603e8107023606ac37c831f17fa04fc474835b086506ae08d81ab00f906de1ed87f88357098c0d5840f11d21c2c42041ab883606ac1ad870b0d4a1f1a0d5c7f511d209641ed8ae88237019408341118b762de42428165022209d45b282550246150422482b10799041e03e810702361c3404b81ab036e1a9208dc07d020e228c3868097036e1aa453786410482095c2ee880b122621a2083c11b00fa1c34083831f84c619342d4829d97420a0410d8732836f103c20888de83571fc434687d2823701f4131841b02fe1c340838641152a164427d84f10b12046c5bc816504ea0444242819704aa06ac2a6411b8e1a041c32385b901761e043a3811b0f11041e1e7843307c21e0203ec07d020e1be429d4107916a041c1e78641152a159c5f68bab1101041e45181a280fb17bc3f2877302fe01f40e283e10a8a22f41ad870b0866209c32086430c8a2a542f285bf0b462eac440810710b608542c084a904b608545e380cb036e1ebc01e810102db04840ac410784ea15142a4854b0342279c0b6816b025202c425281f703f230f203ec41b0ee605fc45a841106c60f3c32086430c8e2a5430b85b917e61ebc45e870b17ce041c41384d90b0e2eac440829b117a230c1f8829d115612f403e806917c2142c296831e8bdf01943b9817f07c213c42c488b508222fd4440853b16f205941388657090a2d945228449156d14ee457882682ff05fc29d88c711f217bc3fd86630df21a7e4778b7f108d198e47184fd09b62ee447745ef80ca228c4718711108d14ee0bf85ef01e223241b68709104e228c37c853b117a1f9445a868509fe136c55545ef8bde232413186630ffa2e842fd862d079e23943db86f902fd17be2ce869f06da17ba29dc46d0a75198e3db88a302ff198c463817f11f6028443987fb04b623fa448c35d11dd06e62ce81b88cc7198c47d87010b3a233c2c384d901762ee43c4466391f623241b687730b3a0f842c384d91122198a2a1c543011e0e2247fc8f9102623ba29dc8810a7622f20bfca3b0e0205fc47dc8d90f2a03ac46348d981e203b43b948cf919202ec3cb48cb8aaa2202450c55511410b9620d82e4915f1c2c45e48a381221b2c030809e913b0fb45644899840a178c5be489189fe22f2384c8bd16fe0e3c38487e4910b159c5f641a38346209a3edc5550fb520ee25882130b011b562aa86d49063155444844fd86da13f240ec8db0a220a4c4db48198e8e0e3c3c447dd8842214a086c10d02f51ede288829313411c861b5835d119d1bce13086f28e3f01a404d8668834b09b40b28b391609068e03288b5071e22f2088c16504ea04440d284490346065a09cc50302711c0e07580ba8de31fec13782870f2a028443986f1044a1eec4c781130e051bc6378889e8e2b238c388c8ef071f0e3c0c3470f88321e22386c35b06c62362380c35b0e011c2e1ad82b68e13019445a470784c617c2382c13f06cd1c0e020810312191c061b688f08dff10942208b1d07e51bf6139810b00ae2c521d6c263151a2ea205dc21b0759023604680ba8df302443658063013d1bce54681ce817700dc05d46f18ac6127215fc49b05e60afa376c16b016103a621380b301d11b7e36f822a8dc7015c5f546dd893211dc26046db866e) (q (ReplayFast.packedGroup 6 0x2341fe873c82f702340bd870d0e4505ee26d817a848f17cc102827a82f71c1c13083f904e6096438385e7158617d4330827b02f61bba0c4c4130b7905d60ba8783031213c42c48247037a13342cc4247824e166211ec4270d19062639a87830ace002c03380590f161a843a4827504fa1b2c12a81890cbd05d651d81750f061e2c1c78749037709b40b28255160a059413681bb0cba02620bac7990f061cd426d83650f1613fc095851f048e08f40ba47138aa61d1a388c16b00cd1c361c7872e8b3316643a4470983f6067c1264599871e1e2a117c6a10f1905262ee8a9502c214040a4822f0b321d7c2cf87808d5f0c8435741a382ca09c40d146b9926a271c35c47078e7a2f5c3a146ef8ec208143b745618a021582100c3210401076635b81d90e9503fe1f0821b01fd0fee1e9841b04ce15641cd83fb0f1d1bb62a986d288eb12a4297847487372dcc04e839a894b02c425246a982d61bba31ac4630d51152e37689e6868b0d8c2a9854a83232e142c4412782ca09cc030812704aa064403783448bdb1514191436781da0d9a1cdc5590c690d9e05d803707a610a41b343478c822a546284249864213fc5548a9b068e0e6c12485ec852f0a5c40347018ab20e7a1a8c68706a22e4237dc56309f1140e37d819481df03bc281452580821492073c0f10e5102ee21380bb04d609d42b380e68dff01a45f145df842a096c2ef46f388361c1a378c2710cc91bbe1388b0088eb11d42c44115822a084459046e186a2124a369c41b144e162a250c50709410d4e1f083db0e6102ee21381db017505ee1a9817a8d8f0f2436346bf87be1afa051c0a30da5042e139810a8c3f0e4c30f453b81de14ea356c26b006d1aa60b28b76825f03c409746a788d61b821cfc3c9073d1a7e27885888b77098412f881481771a7c07880bb0d4e1aa4135869f0d5a20cc3f6821b04c230542fd862d0b751ab61ad80ba8d530d6c3be46a786c602ea34fc19701751a46208840f11c11a3e208840f0efd140e1f0821b151510661308ba082f7140c34740bb82f610645f880ba8d1f136c28f468d8166039233cc25915ed106607884188cc702cc071449384d2141c5138590883309ac076876d0e7a1ca41fec6a10edd0ade28088c0817702ec20d82b70d0e18b42198431079e124c1fe868f104102ee20c83fd082202ec347864f102902ee05d877c8833098c3318419035a2bac320864d04b22a542d48281039e1f02331c6a50fb215542a5464b96fe1dba093c165024d12fe23b84be885b10b41e0461785761302093c127068a09522aeca07024e1a42094c1290ab909ae13e826a8ac313fc3a142bb857612641e0455d8aba07ca216c3850ac109ae135817a80930f74024842c86d30d6c1b488a68bfb0d6c1b688c08bdf2eac44a45bb97fa235a27ec49b078103ee1b680fa856f113c15b84fc8a97106c38944cd82ca1332223c261088d152611a81d1135502b605680a30675139e27383a90b11017e268805f064d07462a581d10a9116ae40881ff1005152e0e8821b041e1d322a4c75b042a2132225c36d06c622e2105c20b0f490ab62258499055a0c6a2a0c1a103ed14ee13183568a4b16ac219450b86da0d6c1b188dc89fb2eac40844f594b20cac3778a5087b3098c13483d88957018405944a584ea1ab2250c50111b911761b4835b06c62332227cbab10f90cee0308012863f0f841ed87868347069c12a417b863e2fc40bd8065034609f419d83e101760d6c1b188d71066223c20785550ded0cee032842700c202cc0718069067629841c8c35b06ff0d8c3be433b97fa0f3c3bf43238b0a1624278859c863f2fc40bd806503461a4c13e81970866190454a8bab10f621f440884110d4d09f6213827c832f0d6c1b188b083070fac0c1417b97d2109c04b82510852065c0bd8a5a85632eac2aa81ff17050a761f580130c962e720d1c427034609f613a80e701ca01b405941a3834609ae21381db84de2b020ecc38f0f19075628681cf0f19068e07881a301da01943b6873d03670e3c3b741ab871e215a0d1c09717d20944213842902f616740cb417b80ca13c42c4843502f601842428327170d065e2c38585064613d45c341858a0e06140e741198d0604640ea417f95be2dea0b6c06700b2095409ac1bd0cf21624227845c8203059412a8197156a19e207cc0050131012656e8390806f01ec30c80f9026a040404880370df2228c2368aa70d962a841be81410ac623ac06780cd17de13145214037820203e401b807b0c3209bc09a82930a220124001805700c605a41be80cd02d9012603d8101012e05fc07c826f0a220a4c048809f00262d2401a80330052012406d8286809302f402481131456275c4f48925142e005409b860a82ff01ec07c85110526186409a806506fa28820b6c96d00e62522080c07b0c320404031817307e203e401b81a302da05fc0d5801308c61b2c0158966835709bc0438089169209540c68a2a8347068c07688f909fe23ba0d1c79709fe1e220bfc07b0c3205cc1f880f9026a0a4c288817f14e105ce09f81730f2905fe03d826f020205fc0028099067216240e0828682ff1b440438168820304040b6c0f900f61864137806500c20df40b6800504de186409a809902fe059459d8b0482ff0a4c2888a2082db004c04380890bfa05a207cc07b04de) (ReplayFast.packedGroup 6 0x9a432181431781147e1e484df8836103c26f451387921be402e841b07e913a604886ca89bf07ec215435184ea11b40488067071a05ac2a282550b0a162434d8134845723dc4e2882511661b8445d42018836210441c88350fd60d420fdcb510ccd06460b0825703f6080433c822b0bea1514561819081d3151c07444db83f607621c8c2690b790d661ac84ff0da503a60ff8c1e8127151c0ff822e8023004404b809301d202ec03d8367072203c43b784050ee103a60d7805d08ce03a40378be500f603c4076876f0eb61dc41ad8700845b136c2748bbc8447158c58540118446024c359842907e204fc01b81af00ba2d844c780950d96118c2a585630aa60042111c1af045a2c1402e4093835e024c02e41b787a206da055c33d08e62d4a049c22709be068411180ab17da01b404944df89be09d41138be90df601ea26fc275154a089a24ec9a512e60e744d8425384a6158c24e876488a724d435c89c708a6315a250c07d04a90b9616b8a66844f089c172425387261bea03ec25300f90b9601b86b305c910b621683bc85cb06bc02e807b017603a613a809508c6018c0744297882e0db451384ec844f0e4c09c41ab86ce1dca0bfc42909bd050e1ad882280eb1b144d9405d80ea050c02e809710060a2c03a814300ba025c4018c171016154c404880f06da0e7c4034169981e128202ec14302d21ce407681ab101e0db45bd8641152a01743598297006d05a602e81ab028605a405d83670e821d1c3a5841106c60f442a985610da505a60bf86b3006e1c4c0b4422187a20b920d5c28b00b905a63a281690e8505fe35984670a3e03b41a2405d828601d4401873d00ba01ec2a98825104605a61ad839e80bb0f840768095104a208c207835b0dd6204428d89e700d2017429282210f35050e0bf822700ea050c135816900ca06ac42a42278a2605fc60b8169806e0f4460b826f050e089c06780db02d22d2401a897c8a27050c03a87cb16fe215a0bfc14300ea05fc13580370a82144c3ac806507a2154c1b685010ea2104436945418a260a2c3a7451380ca0d9a0bfc1430bce03b42a081430a2617a43598037080205fc62845e9828601d442b4541828601d414585408bcf1c945bf87528bbb2c4407c81688a8315043a7440186da10022ddc6c90b33309c5a445418a26215a250c05d00250fee03480e8856f141c15b437f8aa6232a0a1c09702850606316861b152610aa0a1c07507f6060413784290d6604fc1f88b8f006e165c361851102860df453884a10a0e10441bf4143806e10a41f884670a3e158c0a187610f0e117e20782e487f706041b38a8308521acc09f8467006e0fc4288851f0ac60fec0a1c507028506060c0841b0d261dc43b7840f039e0d6c51341818d26060403d826901da144c45d8553081e1e3a0c0c26b0d26144c076826908361f8445d8161081e157c37b86eb0c82153c43e85dd04e6068428d80b900d206040fb43fb81da0fec44a832d081e117a1bfc41b18a21a1c316837f0855147e137821f00622f92289c0ed0e15116e5b9875a86a30f441a8845a893f0f4437643458ac61b544d240ff882e1c3a03ac07501fe03c4131834517421efc356845b0d0e18b424f8b8a868b01d407f80f10bf618b45fe880881ff01d404b80ff0d5a019407883670e821fac1a2440b86da144a07fc09701fe1f142ab872281ff03fc205451386b620fa205c0f10e860d6c35281ad881e1d1207fc25901e21c0c1ad8839081e1bca03ac0ff04ee10a4078807504d61ab4289832280eb03fc0788277085206b426f840b00f60f4428985850b12071429985671336036403a451388ae2cc427c440b884e2fac0548bf100d2159c02b8071006a13bc0e284cf078a060c1e0840b0b8e0f1c19e834f17c510061ad886c835b03fc07881ad04361c0c140835b0bf618b45fe8866835b1c2c3a940ff812e03fc13580f1027310a438240ff812e03c4130851f035a03fc20784010f2604e43c3440181e2086c1f08703080210661ad88ec835b03c40e2854501fe103c20c821b0a2606b220cc70b0f0d06b6078827704360f8438186e706b6153c2f7827317a201ec04a80b90a361b44019854081ff03c40d6841b01fe1c2c39741ad81e210642fd862d0359155e1ad8702835b06b418f85ea8a3f0d9c34780bb04ee01ec27bc94b161a190224fc35b100d0a7e4a3847f05b224f2096c12d053d107624f83cc82e702f40b943fd8ad2276a14fc92b0f6509ee2138662848f1264601411187be044211fc563155a26920b9c3d702e5045e5dd8116845f154c5c18c5082f70c840bd42018bca17d433c41d984c62a7a0bac59d02e9024e049801282eb161c5b88584829305d430c814902ea10942ca8ba308822c7422183f30ace0ccc1d38668829305d40a481d90f0a1db435b86fd0e8216ec0eb875e83b305d40ec87770ede0e3c27f84210e7a13dc034820117a6099c2d2875b0d0a2fc414f807a83b305d40a481d9048e0fe413a82730a221d0c117873b09fe01a433484ab047e01ea123c26103ae0fe4139838f0ec108fe1c985570ac628da0ebc20504ca1a242d48685153a1a0c2f4855515ee090411f865b0e3e075a117c74304c61aba0bdc41d17b105260ba81490f0a1cdc046822f0e9505260bd876d0e5a096404683f90e8209741398149048e1d7a0bdc17b0e52))))) (q (q (q (ReplayFast.packedGroup 6 0x17720a1c41b0862068c20782590a061d8a097c19d044e011405d8065020604bc1ad85e28207098c081412f81760194022819d044e04bc3928755081e1172097c0bb033a089c088827100ca0114131827702061a2c2fc840f0b72050c1fd803682072e840b5827e817701140ce80bb006e098c1138b1709ee10443a84045833a089c0ba812f150607143a78545008a1d6c34982b0808b05d40978a83033a1a4c088819d02ea04bc0328a83038a1dbc1ad817b006e146c03680b9084e089c3a78729022e10cc32386450ba6168c0cc871b020601144e783730ed506662a281210336153c2bf857b03f212a40cc419b824209c425281f682f71514113874f02220f442a98b8b0c8a168c2bf857b03f2084c25481b70e3504be0ba812f16b60442097c19d0eda0d8c20880bb006e05ec11381750222127c27d812f0de204420bac19d02ea1ddc0ce82270eb2106c359803703f61e4a0bac19b06da05d40ce8227034a1acc12941a5885216740e882350b0e0ce452441a38e4e0d4c22f873083370444138836d02ea06740cd86b300c602c40708069027e2f8a0cdc17506da06e20bac41b033a089c05d8b1b006e05d43ac875108220f3c3208643152a1874124875282f7116c0bd876c82eb02ec01b819d163604440d1827102ea1e143bb85530822127c0d284fb0e22159c0cd89a4834702ec0ce825282eb02ec01b819d1636044413881a302ea1c442b382551692079c27c4175833a089c21481748347067408881a30c6a06940d68673171506960d181a50d9506b6214871b07a21504191419d822205fe451800e82f72b7c1e7416b84ae1c920a1cb170ee104be278869f02ca2adc07a4111825e067420d816b02fe04bc1ed811100ba0714356807b0286095c131853b0bf618b437485231071050e2a2812f022201740a1821507c20ac421988110c8609cc28d85e50f86096c2a281af075230645e681b482d705fc09783db00ba07142a28b1700ba044409783d3028619bc219412f822204bc28987470d66044409785130e7a1d0c356835b0e4606b422e412f825e0e4c02e81af0abe04445ae8344825f04bc0ea800f00ca0e4c088869f0a8a0f241008824825f044402e812f08da1d2c3a1816b0e7904be08887eb082e142c218864108520df4288805d11fa26dc126812f107e21140bd8836849b20ac27f882283ab017408884da825f106c0974111822207540cec0bd032301740d7855e82231c2c0ea80bd063e0a6438581d507b6106c02e81af038a15141d48347006e1ab408886e9085e064445d83ff0e12083444a824d04e6146c0ce8470822301740ea870b068e1ab414c8517017a0d9c134841b0c82190c322864d152a179431585bf0b4616a42c8853b0a0a22ec3f082150d7e044427185df019600fc324434787922c5c45d429980ba106c38581d505321ba447683ad11750a66320864d152a16a4286853b11810756223834708da1acc01b8a83053207521a3c4470d6600dc385834706a1111e385805d0b7a11b43b784470bc717ec31685dd97fa1e1a2dec0bb00f61c2c02e83510c9a16a422385bc86a30f3c1a845bd817601ec13489c509ed0a6636182988abf09bc2ee412f84c604ba0dcc429037104be12b812e8793103c363838307921aaa1fdc06307f602020fdc40f03f6157a2a0c545107502ee05d826b001d148e1ad80ee894b069c25245138d5a003a274c09f01c5041e1c98106875b095c1d644db962e1cf207fc3db163602ec29180fe820f1d0c38981068857167411a81d10aa6293a07fc26901760f6c07f842b0c822a542498af30b1d11b6032800e87eb0f2c1fa41ab817606aa088c21502210e6e20f839a88bb03c4352425f84ae097a1d1c41f0745106602e880c881702f4113436786520d9a1edc0bd06cd006616880188093103c02442ad89460ab21d0c4ff0c290e461b6841886d3115c2c4419b83ca066a1acc6df04bf097c52043518d8e235a022c103042601120dbc121033106462af87f283032c5c03d416b84ae204a09ac4a31699041e1e8835881272fc401b400f801e159c0498b49019e310a049c093020e003c2b38bed17d600dc02e813502d61fcc44a8191117505ae1c78b7f0fdd04d641c81351049003e083805d0126024403186d1013e060401b8c1717d62fa45f8825d001e1fcc45d883903222252007c35b02d6095c078840b078e003a0c0c41b00ba0d440c087f3117620e40b08a83169223b4034890a83030e4c20d835b02d62a0c5a4806906d2073c2838b7f0d0e06dc0c04369883621142a983d109fe162c0c0868686a303c458b416b904a2dfc3f1413584ae03c426d870b102d041e00880fd8df209d4236809100ce05ac12a8b6f020e04d2049c0fd0ace2fac01b83c917da0d4402e851f06c60d6c4198093111d0d4662e803707060f2407e841b081e00440a0835109d218a4315809b01a203343178643074210ac157834f062e117207ec6f900ba106c20780110122018c368809f072200dc2138c1717d62fc401a80fd07b6151c28981c5099e0f140c1838106d21b041c64513885216742fe8bd5144903f61c8803717d209745f58063013e024436886f900ba106c207825708160f1c07880fc881700d462483c103f2153c2f18a7a87231be402e840f0a261504541851f0722102a2a0c41b081e151c333867d0c56) (ReplayFast.packedGroup 6 0x3e00a800f012e1062007c01502020e4c13480ed001e09bc552800d083e21ac03580fe801f00540808097001a02ec427867703b221bc12c83cb001e1f52080c00d17da17340348415012e21ac2a9826901ff141c2c98685153a169458c8187188a1f5207dc00d118902ee006809710b9028600680a080bb159c334401580ba18645c68425002a06bc1fc809f04ba1a8c0d78825102216ac4158547083e15f425780bb113a207a02ec00d002a107c42183f5105203ec2cb805c81f7003400a841f10860fd44148553176a162c5ae86831036168c07440158d460052077c0910da2109403184e9005200cc0328117113a18645c6823301b6056456c84bf06720da204fc4250b2a2e8c0bb85850bb2161a00ac015171a154c1c98563084a06bc05e80ef0122018c032889d0da2027c27481170b8e260401980350052276c506890113d628644938019826e0062077cb8d0726158c2a989a501de159c078c66912d60334039892681df00340488141017a2e341c985630aa6269407985c30b9210940d7817108b2139c030832709d210340198029071214fc2c4848113d6283449389db026e042200ac6a3002902160068a3a802b021400a405d801a06bc2598b9317b616142c3805908ae136421c81e904de017445f4085801a02140778a83173d03be2b3826901de09bc2cb8b49019e0a22077c00d118a062445b4085801a01945b188b7071e22fa00ac00d035e0e4c05e808514b616740488bb50a2203c408b8b5d047e158c07680f313c217142d8816d0da2018c00d80a501de16ec5a4898914da25540198397002a27bc53f813707de011e164804681e300340428511176a1674032806106fa16ec5ae823f0ac603b44aa807914f103b60068aac81cf154c2ea89a4817720840c4882480bb003445b8829118a1f9c1aa83210826096c0b0832e808b00340424011801a22fa007c5ed045d003602280f1001a0a2c007804501da017439e827d0ede00dc1ad80110e9e02ec0e2806307a2151407d82b10eb502ee022800f01da017439e807d0ede0d6c13e803704ea1db420885670e22038412a828303c626b424f407d8d3e049c0de84cc80bb003c02280ed00fa01743b6407d808a003c07680650c96039a02ec045001e03b40d9400f801e228c007826b006e2d8c47b8065083601740cb84df04550036006807d008a03b40c886c301761acc01b826d0022045c2148b11013203e409f83f1169219740c580ff122a088a07fc04501da014438c871709be1c72077c03500722d2205dc1bb04d600dc022806501da144405d874b0e82104408340bb88520df402280ed16361ad43c2841101fd01f60078097012201f41368933020101f6007826b006e11b402e850b0a2201f43f58b5d0a3e088440b407d88520df4285841b0d6a0f44348849309be23b2006c04501da106c05d8777001a00dc0d5826b084e09f403180e70e7a02cc280816101c601a431e400d808a03b405d877706da10a41c9807d0022039c006873d0ede13fc077876d00c610ac07dc76f04ea02c436580e1034e19743b8818b176e0e7a077c4110459003602280ed01761ddc214800d01f501f61c9804501da01943b6841101de1cf413a8165099a197419d84630d962f9403e40ef8726241c14b40bb8852003c032844b02fe14441be8a2100db0adc12640498c4219ac3368a950bca2efc2c74045808a01b4131841b0092102c05d82590be203bc207835b10cd02ee036804507b6102c03280490aae1f3a036c04507c2106c02283db022201b403280630092102c54181c510b2215c20786e906b61bac322884d0b46101401b84270172146c0cc80690a4a1e82036c049008a102c05d806d07a60f7435688710fa22a6443340bb80920114205806d07a60f7401b86b310b101b6022840b0092044413a80bd08022c4437f80e0809301141f08049008a14ec2fd862d08660d3c03683db083617dc2d1820d04ae214c27d84ef096611d429b406d808a106c024853b0bf618b4374806d0be62a5420583db017a044413b84270206050c1ad85ee80db011420d80490a7617ec31686e9006e0e4460940498092011405e86b30271012605d8049083605ac3208a95008a02f41ed86930816074411a84290a920fdc227837306b626a2024c111008a0f6c05d80650836102c05e81c50a8a1a4c097803702d6190c32285e50b46146c05c842700da01241ad87e1178e05d2024c111083601141ed8065038a102c097803702d6146c0368069084e02e432285a3017a1a4c024852503321eb2024c111083601141ed806509de0714205812f006e05ac28d806d00d2109c05c86450b46190c31586410c3a02f434985450852103c024838d08060e040ba834b069213ec15783c5077a156c1fb854d06e611dc29b417583321eaa0b5c045017a1a4c374843306b622ea097c0bd0d26102c22b842907262cc41f88b0a817702ec0978037008a02f41ed840b084e17f40a1c4290b3a08d40e885850b0e292422b847d07520cc436b412f81760114228832d10fe103c1e485450b121364544887c8177011420583db022202ec01b81038a3602e413884290b3a16142c383a908ae13cc203854d035225fc52240bb808a0f4c1c9840b017a10a42ce83f10b0a0ea422b8407187501160ce8045017601940978227020617ec316814306b6)) (q (ReplayFast.packedGroup 6 0x49403280a7001a03f40778b7f0221003630c8037000a02d45a4806904de039420a812500ca029c00680f100ae01c401981ed038e03a40b5812b034602441ae82690c7a06143408685172a0e84120824b0bca16e4234848d010201fc06281cd036103a605a8b4904de039402b80a700e200cc0f685990c3200340928065082a01a401b86cd01d20d7408b8553155e12a42588109044a056a078c19d0d9a0692053c12500ca02d45a4826f006e001430c8463122a263c0b381a7012a062c0c681f702262acc1f886dd01e2081c05340f18e32040c080810f01e2151c51484ff0b0629f2092c0b51692159c092846302ca059a092c6191692159c607812482f7252405f8982816b00dc002826f016a02c402c825512ae0a1a0b3c26f0cb90496032806104de08f401b800506760df4092816702ca01bc2ae84a10d95059e288800d1441049646d80fd06aa036a060c0c10356025c0d440c182f603040fc81bd02ce052410781450342049423341bd812e00620bdc0c102f205ec02580df024e2dfc008417b818205e462e800502f505860b081cb002103060fc80bd0352059c10d8215027e068405080c101f609cc0928bf108ce05ec0ba83a3082618c43158bdf0a8a04e42a58b0e83770c2c15541b982962daa09ccaed0b1102a609c80a90c32217a054c277015206ec0dc88748377086c43883df04ee03ac05e8bf1046a04e42a483e710c62c443348697008624220dcc0eb0272187c37e8850836f03e40388668801b00345da4149801a05220dac00d047d06ce006869c835b003431241ab801a19da0d4c00d0b95059e0068166834b003439a41a3801a1f220cec00d0e91066e00683e48333003440d4197801a213a0c8c00d111506260068882830f00343c84183801a226a0bfc00d11a905ee00688c682f300343ba4175801a22da0b6c00d115905ae00687d482c700344324145801a1d5a0a1c00d10dd04fe006885c8273003443b4137801a1e52097c00d0ecd04b6006877a825700343fb4127801a1f9a088c00d0ffd043e00687a2821300343ce4107801a1ec2081c00d0f71040600687bc81ff00341b740fd801a23ca079c00d112d03c600687b481df003442540e9801a20f206fc00d1051036e00688e681a300343c540cd801a21aa05dc00d11a102be0068860815b003441740ab800a00da054c03b0eb1028e0148c2e8137025c01d4003812e000a025c0970095024600687fb09da1f2201dc04b000a00dc01d80fd184e2faa01dc005006e006421183e90882012c5f580a90ace03bc06f4019803200ec002803708ee036406680910b0a03fc05d80ac812311dc048852f0b1202ec074409188ee02b4078403b8032012c002803701e600ec2c28457097e12cc083403b803200ec2c4852f0b3900ee00c847701e60aac00280370b06115c2a684bf070a14f429a803b0122028c23983be812300340028037003211dc2a6853d007603cc22b84bf0a6a145c2a282ab0096045c2b38aa1159e0f0405780cf013500ee00c80f308ae12fc29a84770a9a14f42618583055602440258117000a00dc06d80d102aa041c368803b0155026e33b809a81e7006423b8005006e0fac079858508ae0ea408140f3800a00dc1f5801908ee167429784b7086a16241e683850a7a2c9a00cc04b000a00dc080801901b6033c084858508ae0ea407980448213006406780db0122001401b859d02120714368845717e2109c5f5803508590426025809f800a041c01b40198202001401b80190b0a161c23e809f01b20334074409f809600642c2858709b2115c2a281010b8e01142598aa106f22b34084850f013d0426006892b115a1fa4122886080330034048804b022e001401b8bf117d6167433b8567038a1b4426780290031040e203854d070a2c9a080c005006e0fac048804b0206035c08082bd0da2041e2b38bea8207024400280370dc60a72080c31d0db60c6a07fc5850096001401b8457075212fc079c40709660f045508acc81e312fc26384fc81d3115c2a6853d05860f0205dc4b705fe0f045a2855b0a9902b60278616814b00343f385e110b900660af89c9123227e450081450031026e4fa896501360d044f9409f801a22b41078860813700345e489c913ea27c448c82e308a9012e0018005182e00da00cc00d0f4d000e002803700321164032843f08460fa45d1814109ce000c002803706f60c9c0c182bd00960ab418d847706850066006806109ce001401b8065064e28ec006832301220cec0328141015a2fc42138beb0cee133c55c8035006600a41e081830a9a036c23b8485021e04b200ac25706b1001604b8004801f03a433a825e800b001445180fc800b003c30c8005001e025c00a880304c6107c4048b8d100208140ec8019048601944028639100d001600786190136001400cc393001e2e3400a8563012e027c08b85530032001c02b856700e203bc0148033140205540e482190f3d006607889a4800b003c22c842500c213a40198029006a0294002806507262e342b18097017a139c0a08327081a0e2429f858902f2154c49389eb1432283448089db0032260204dc00d0726003c5c680150ac6025c05e855307b221344d2841f013e03cc42c885f0b86099428086590d061a143198a9d0b4a0e8c04d866900d2215c58c816302560e8436784ad09c1) (ReplayFast.packedGroup 6 0x66659289da832f135c4b080731315065629a89dc8327001c4bb4191829208ec07989c8831b06344c380bf12a106364d280c701862412076c37701d901fe03f818b983616da0c4c005173600da076c3e701d9061629e841c81ff189c07f4183871e1eaa0c0cbf1030105fe16484b482f30b240cd417385920a3a0b6c2c9054505ae16482a082d30b2415c416785920aca0b2c2c9056903fe16480fe80d30b9c034416185d201a20adc35f00d105561b5806882a70b8c034413d85c201a209cc2ed00d104de1ea8068825f0b74034412d85b601a2094c2d900d1049616b806882470b54034412185a601a208dc2d100d104661678068822b0b340344109859601a2081c2f100d103e6177806881eb09642eb40f3817a045205bc311016d03be1db854281d311ec0dd40e181d601b2021c04300d1036e1ae8a2281a3032449040bb895e01a205cc155167a07ca05bc1530a1102c60068238815b02b410e821904121d6a056c0e90279024e18e80ef00d1020608480c1015a00da024c03101f2012203ac31901b601a2024c517007e0054024807508120c9413980b680eb01d42138ba50da101d601881c508ae00dc1f8817316622c44563807480df114c0344015806205140bc8101002a1a8c0494049809201bc0a48065010101be075804900b204240428517007e2fc401b841f0aa601ac00885070b261a1454e85a516321ac4037812680b3037c075819c809300c413e8275006e0164075813f010a145c03e803f024e096c02484ef09d61c442b38a4504aa038422481e3049d01262c485450091016613e8037006205143518178806300c401f8517020100c60d080310d5201640f884e480b300c432b89e7043e02144a28710806309cc0d08031038204e2018c9e704e600c40708059016100c60188168815b107c2a983d71789025e1f18068809308541eb8553083e0122034c00d00d2025c0568069114e05b45bf808d103d02b603287de812f01a400688a5012e229c034838f103d025e0468069001a05b2034c0b904ee01a404d825704b202b404b80bb0dfa03d432788d28177025c0348ba30b2a1f34395821b16bd02e6131809700d2023437e80f501e606542aa85f3134a2a542c680b90d760a1205cc08d023210942b380670cd2016c57140af8aa601ea056c0ad00d203d41318097011a075c327882c815b1bf4034409780d2023413b809b012e03ac39f877916fe1caa04bc065024501a613b80690136046a034c26304ee028401d8103025a06cc12b83570be62a5458b809702fe02ec03481cf084202e428d80ad0b1e04a4595854f1801025e0fc8277012e02bc01d823b046a095c08d8b1717ee05fc2f98a9504e602e405d84210fba073c06884fb015a153c0908192812f028404b811a824703ac0a4411b81d604b208ccba30509043e0878217042204fa087c107041a043a07ac0f5001a21e207ac0f504ee03ac04d875c81eb064407a87d7174622341318119050217cc54a8a9b110d046613b809b15f103d64d381910b2a223454c888681e7158c44489a48033003400c40f1924e01e451140ed8b2a10f201fc101007e02440a48a8302f201940d481a504b2175c09b827d010100560a48a8302f2051400a812e8123025c006803a80d302ec0b682c5032100fe006810100d200fc04880eb014203b2048c0bd03521a7c27881890aaa03c40b28275012203d411a81230dc903c607e806f80ca05d201fc0bd020200fc0c4812700de04fc07d83df0aaa0254078816101bd03c613e84630ac60fc44b8406f835e045c0c481fd024e02f411a80f101be046405e80a5020e258c020806f00a2243a078c1890aaa058201fc0f1041a03ac05080bd020208d401f80150ace256a00ac1c50a8a005201fc0eb04c60d5c2fc85b901e61084491803f030503c607580a102d6065c10183ab0be62a540784119833e07f40488117017a0044228842100f6049403782670aaa08d42c781190235024605080eb01f60f7c13e809100f504ae1c7801081db02f4076807d181e0262034c00d020204ac27880690b1104ae006812a80d301a405e80c101da1b6405080eb01f606242aa83df02b609f4035c01100d6037a0adc56307e2292a076c0c1017a08d40ad807b01da158c1f883d71495056e2138b1101c503c60da827d01e20332095c12b036a01ec07581890ab202f42b1817307e228b2095c0bd00d2049421380e3010e02cc04c8063014203ac093801102ea1a8406f4125884e315208dc1550d7a055a080c00d010903f6008838f01bd03c60e7864f033103be07780fd01e2040449f4111969e274a084c26304d2037a081c12d015e08340b6410181fa0b544a740fd81de03c417582d3128103c617782ed05c903be14f847f05e20b6c53240e98436082a06dc0db09ea0cac28a40db89ea036c17182cb1281036e49b82d714a902a6054800d117102a606d80a90dfa224a01fc26307be086c075825717ee151c37a811b0c4617042fb8551008200fc2d186490b0102a6054814901d6193c46e40a981d2025c05440e981d222e460b80db117203bc5c6889281df23940cf81ff01b607bc5ee40e984ee026a068c26304f102d65ea837a814f09840eb409187060e6a006c6b3001902060ce80d116fe0692006c00d006e001430c80ed0ac60fc451681730796061a006c28b0c32))) (q (q (ReplayFast.packedGroup 6 0x7044ec401b809a0c444e982f9139a006c099814b1386001400089d10ada276c013848b02d2184c2e88b2f0ae6071c4ec81c1099d006e194804d0622274c17c89cd0916023c3008af5003601dc0b48025004e25dc0ee89c280ef00044e88395072e01dc4ed401b809a0be44e6800113a2006c1c98397069a25da00dc04d0622274c17c89cd091605a400d8050811f013418889d3060a272c235800113a205cc1c589d903823022026c00113a201344e6812913a604844e781950002274402689cd0242273c09489d313ba023c05b89c8811f00044e8804d139a04a44e98115139611ec263857113b50136161800113a2126c25189d30ada276a002c3930002274409b83d7000a274c06c856d0ae615e44ed89d91392023c06b81df138619fc0a4832906e2273c33d8135139a009c026408f800200144e889d30ada276c1eb8137079603540c34005800227441eb83cb011e00140c3408f8002274409b839301d2037405f8977072e273417f808f121902fe24c800113a202fc486804f01a60c444e484450aee27642ca8ad481d300044e8813707ae176c0a440dd800227441c989db07320e544bb84611399036600089d107ae04dc1e5839313a615b42b9857913b627644e481df02b2081c38e80d58002274406a8977072e273425189d3072615cc4ee857913b219fc4e48ad103be275c0e389c30912035c2c18023040e275408f84690a321684328817e81ab274c00089d101aa128c4e68013121a035c04340d58726274c00089d10ae615e44ec8a731391033e063898a811f004c4e6898b011e0afc4e5408f8026273400089d100d20bdc04740bf80260b1c4e6401380022744009812c811f01e44e740878af2272202fc16902ca123c24a834113ae270c4b08529031d004e00989cb131601e403989cf12c20cdc0258566808f120c01ec53d00bd005e18180e880270abc00089d10026276c1ca8571139200dc06783c080270004157803d05360c6c24c831700260ddc00b8021017a274402a813309760f0c02389d90b5a14f457a83cd010e182c0b489c3091e275c26981e51625021e00089d107260e5c2b28977045207ac0b7405580020abc01e829b063612644e88b3f098227641c58ad70c0e18dc043401380020abc01e829b0636005c01080bd13a2004c30086070c122bd431b85b51562011c4ed8133093201542608ad513b20e2c043c1790aee0e4c1cb89c9185601de0f0897680ab0004157803d05360c6c4e88af51562276c24c8133062e0084295853113ae2754247846f099205a41c9839712ee2b2c4e180f702760a444e48539148d004e00082af007a0a6c18d89d115ae276418b80130266065402a405f8062153202ac479098200c422b40138002274456b89d9055e00f414d831b062e005c01080bd008e16b457a801306fa2774194816b08de160c4ea401380022744295853113ae2754247846f02d20f2c0b6400180aa274c06e8001061e0bd4180890d139a272c010846b002e004c02f80bd07da11342d78ac502d60ca4235848b0b66195403b405f80aa274c06e8001061e243418089cb05ea2734010801300be005c235844d029216bc194819c80bf0374000830f121a017c4c54077945e05fa02fc073017e064c4b0404586e20522009c9dd01ba0004187890d008201544e981471392081c09982f5139a10ec080837302920fac06a8037131625dc039839d12c204c44ed400181f201dc06e800107da01544e9830905fa19ec4e589cd005211ac2458087002605fc3288c4b00ae16840a589c3008a2cda009c0dd00020f9c33d802905fa27344e7805513a6044428e89dd13aa10dc01b80570026132c4ed839d12ee023c206833500bd021e06e80010cf60fb4043407781ba00041f680f90cf601dc043c133189501de06e80f9000219ec1f68c4b00aa274c06e80f90612272c23582fd139a00041f389c9139e055c2b7857513b627641d8867f12ee0d844eb404d969e275c19f81ac8003037400089cd05fa03e2000c11900aa0abc03a80010cf6013406c8c4a809b037402783f0808b00940c940018232015415780751396273c06e89d3072601dc099804d0246000402b8013084e0112000c48b02d2059c000835506ba1a9a022c38701ba01544e9848b055e11ac308865502fe145c088851d008a275404384cb0789048e31d898a80ef03741f5811900aa0abc03a89cf024625840a8807701420262091c0dd07d6312a08cc0dd061203e648680e98336273a06ec05513a603a408c89cf024603e406e41198232272c19b812e823303a402a89d302c2046406ec90d139a03740cb412f81d204bc48680dd00aa274c09e89cb023227340cbc1f515dd04f6074812f121a03744e4805513a62bf42ba89d8825f01544e9812f02c203e44e689cb139e0a944ec805513a615a40cc40e981d201544e9890d01f2273c0b089cb066e01544e980e9121a058415389ca81d303a40cf83f681d301544e989cf027a048c4e589cd15fa07d41fe89d880ab065c4e681a1121a0c4c074819f034224340d180551392069429a828d018106960d0890d16d2068e0d0890d0626065c4e680e9939e042407489ca8343066c4e78197139a0c3408d82a91395067e21d89dc833b2b140b5419b80f2262a0cbc1970336273a0cbcb43032e24320cdc2fb168624340a983071395) (ReplayFast.packedGroup 6 0x60428b803e801306344d24003957613fc2904001801200040508003001a002400c804902010026006809b001a00b437e80090472005a004c00300ca00242338063005a0ccc1b8837506720cdc010843b007619a401c801e8077000c032802d00c60024233833306e20dd419c8337004210ec01a801e804300ec3348035004100ee21280b30bfe1622004c00300c6002458881b6802f02b44fa899500f22462001c00d002e000c04f4017807a005c00080a0802f1bf40208017001a02b44ca4017808200b437e8149002e017403382830076016c1d340418dfa02c201ec03d02920034020823101e62652020c6fd001a05240878603007b005c6108066807700ec4fb80c7123100ee06280d0805b301c62586688003000400681bd002b03ac00a40018062003400b80a50226000200bc00d00ca00b401d814901d6005c006807d010900ee00681bc805b00ec032800d00060524020800d0006109401686fd047202b448c403b801a000c03281490d6e03ac3d481830f3500b66258c0701c5008e0aa8022804b281448f811b1421008e0ad80a880431314037401f941e286c08d8928803b0524006877704c6019439b8259003a1e5c5f8876911321e3200ec14900ca1cdc08080f5040a1bf43b4401b80220de2009c0cd06aa058a008c00d00260ddc1b98011003603ac04d81488037004c1bb80a106e600ec0a4810f0c0500461a7810702ea004400d80a100760524020801d00d6037c0c58082803b028400e8275020e010409f821100762464016813f020e049c0898b80803b00ec11d401b837a00c400d807d022e02940c8401b837a05241a78107008201ac0de8059002201fc0ba401386ee0dcc00d800d002606f428b8585007e151400e8517007e09c42c385270cc9004e1bb8517007e14b400d83730de20ddc006853300360dcc00982290b12151400ec1490102159c28d4013801a0ddc06085330a5a006c25e813306e6145c4fc89fd13f61224264846902fe194c32c8ac5018227e4234834f0062045c26e803b002600040af8149020a0c1418789f113ee0f7c0b6401b801a0ddc1b9804b0292006c075807d002f005c02c401b897a145c4d3852d0a66006a009c0130831006e4ce899f08d226842648171026612240bf86530cb2137200bc12b02e9004e066869502c500164a18951022a24e2000c00113a2006c4868005020604e4096806913a6273c4e689cb0936065459140058026006c486800113a2033c00240138036243400089d1003a007c01089771386273400989c9029a274c2b680228027006c486801f138600844e684a7003a25dc00089d10aee15c44ec8adb13b5001601289d3000a273417b89cf0036066c48640058036243415780130002274400b89db0ad627642b889c9000a00dc0e08b110781005e01289d3002e12f402240178036243401289d3002e006c486804d139a004c0a48047004a274c00089d113960c5c1e1805506e2276425d803c809b011c01289d30932006c486800113a20bcc4e583c313b211e429e83cd007a15340e08671168a0eec07683b3017213540f24047826601164ee801b121a01144e6801302920ca401289d3000a011c23d8303167a273c28b852900be275c307833f01fd011e4e6801b121a00044e583170a6a0152022c02513a6001400d890d0002274417989cb008a276456b838b0c0e18dc0bc4045804a274c59f804501da19c2022c02513a611e401e4025808a001400d890d131600dc03982bd004a2582022c00113a215b44ed857313b212a400d890d139a0c6c0498013008a011a017c5cf02d1008e16389da8037013400d830b13a600044e8857313b215e42b689c9160e276a00dc0050036273c026800113a2272c02782ff13a627742bc846b0ae615b44e489d913b6035c53a8b5912ee270c24680230382160c4ea851d005e04cc0bf80370ca20ee42d08b2d023a071c0be81db046900be00089d1009a013c17f89d30af2272406b802f00a1013e4e580050036273c026800113a2273418a807100ae275c19f81670c1a2b14027807713b215ac16f89db13ba091c4ea4077809e0004026801b062a262c03b89c901ae006c4e78c4b0c7501de23c800113a215c44ed89dd167e165401e404f8002013400d8315000a262c4e8804f03a612ec4e480c90ae215dc0a489db13b200dc25c803c80af0004026801b062a262c4e88057009e074c25d89c9019215c42bb814913b627644ee81850b06134419e4057939a0004026801b062a01c44e58005139e274424b89d500ae27642bb856b05be27244ed860116b22bd44e1802702d1015e00d8001009a015c18a407180022744248848f092a276c4eb89c3029e2d644e4857713b2015e57d89dc804b015c13e8070803700044e8804d0622274c043804d0002274406b801b06e205240dc89c3004a02740998c07011d0096026831113a600044e880250ae615b44ee89d913b62c4c4eb85830a322752012c04d05f2273403b81c701ae0c444e9848b0372270c01381690c2617442588b2e8037035c00d8149004a04cc0a589c3145e027602682f9139a009c18889d3060a272c235848b02fe19442d08af5165e05a40e3809d0726302c4bb4025809a035c00d81490622274c00089d1004a15b44ed81e1011f25dc061898a804b013406b831113a600044e88573046e)) (q (ReplayFast.packedGroup 5 0x2c0328001012a0cec00d802900d6004c03d8009000e259a004c5630052013c0248009006a004434c4013809a025419d806104f612ac0098016803701841e383d7012e00dc13d84ab00270af4051803900f100060058065002a02f400980670506016c012804301de0004075821b133626944ca856b0382268a000c065017a0054009828300ce016c02183b501de00941c9856700d600041ef801b1176209435088b280030134000813312ce28b45098053062215540138a330296279200fc5850002007c02f80550c0a00f40e18041061a057a005c015017a00fc610800b0116139c1938042802b00ac075821b050217dc2df8bd1006e01cc00a402b80d60194015804b006600940398097145500ce2b1837f146d005604b8014803f009402a40058066295c002812d14bd006e00f87e28023004400d405d802218fa011c01100450076008801c80a30044070404b802201b2020c04100950126008804115e1010e020840c805700442884029808200a401580e2805f0104017401980220062017c2c116ea038a012c01100490086010803100e9009e013802e807f024404c4039808a0aea008c0410022010c01c403d808e0fca012c045004900be24a802e804b00f4024803f008e014c01885c7004900fe1d7807c807b02d402f4033800a01a408d8a6a8037154c149401786f6004600b803f008200f40038c3f01ca004c6078251067600cc04c8001007e0044029810d0a6230b200bc03f0022013c00b83f30956006a00bc05104e600fc0088053001a000401e80550a6a005c11a82a7037e0a54010401782be005c0ae405380a62e5c027403f80ee00fc04d402380fe0524006805d069e03ac0118bd100b201ea03fc34f00e10096012807f0212054c48e407f92360494501407180e202aa023c047015501f602780e5006a0b0413a8b55074901e6024842c80bb0174054835d116101761b283551181004e02e801280ef062400940738972004a038c43f002501be053801280d7023400940658dfa004a02fc17700250166232801280af042c00940559846004a028cb150025013e3348012809b2b64009404b963e004a024c4230025011e1f48012808b0f9c00940438b2a004a020c425002500fe2cd8012807b0dd4009403b86e2004a01cc443002500c621d8012805b15845104021863601ba00fc0fb11760194459838f0d6e209200dc333074d006623b84c6802f22a4243806e80270034042800d0025005602180ca8027145c01f8031002a06f40a2813f01d6050c02480c107be004c00d8a1d0b4e167c1f84015802a06f40188049013205d4044800b099a03f200ac1bd002a) (q (ReplayFast.packedGroup 3 0x154c017800b066e0012005c0070076000c01780550012006419b80208007003400080070076007405d834f17e2000c3b7876100de01ac3a14003801a000400e8003132e1d6a004c007007602440294007800e0134022800900ca158a004c009009a0034000807100161dbc003804500f61e1c03189a501e200a423380570ea6003c3b0400b8002036c00e4009801a001c02c80ae800f01340008007008e007405d8155143d001e000804700d6017400e815500590006006801500160194035801f012a000419d802900120094018807b0ac6004400380350092008c24e805102f500462b1807b0052039a004c0150282) (ReplayFast.packedGroup 1 0x24400180010291000e003803b000a00f4002804700050016048800d000e00ec004800300f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18511 : (runProg 6 (evenMask 217) (s18511,get4 s18511 0) p18511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h63 h64 h78 h79 h80 h88 h103 h106 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s18511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1418,(R (R Z7641 u24 24) u88 88),Z1418,Z1418⟩,(R u45 Z2305 45),Z3632⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u24 24),Z5657,(R (R u8 (R Z377 u6 6) 8) u24 24),(R (R u8 (R Z377 u6 6) 8) u24 24)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7829 u64 64),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2555 113),Z3882⟩,⟨⟨Z883,(R (R Z6485 u24 24) u88 88),Z883,Z883⟩,Z1855,(R u63 Z2796 63),(R Z4628 u103 103)⟩,⟨⟨(R Z1169 u24 24),(R (R Z7341 u24 24) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2083,(R (R u60 Z3078 60) u64 64),Z5023⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5533,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1441,(R (R Z7663 u24 24) u88 88),Z1441,Z1441⟩,(R u63 (R u45 Z2396 45) 63),Z3686⟩,⟨⟨Z541,Z5694,Z541,Z541⟩,Z1735,(R u113 Z2614 113),Z4106⟩,⟨⟨Z967,(R (R Z6822 u24 24) u88 88),Z967,Z967⟩,(R u45 Z1873 45),(R (R Z2865 u24 24) u64 64),Z4947⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2211,Z3331,Z5341⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5566 u106 106),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u29 Z1470 29),Z7699,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2484 u80 80) u110 110),Z3758⟩,⟨⟨Z571,(R Z5728 u103 103),Z571,Z571⟩,(R Z1813 u103 103),(R Z2676 u124 124),Z4426⟩,⟨⟨Z1003,Z6850,Z1003,Z1003⟩,Z1984,(R u113 Z2928 113),Z4970⟩,⟨⟨(R u74 Z1349 74),(R Z7484 u80 80),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2239,Z3437,Z5419⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z5612,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u29 Z1555 29),(R Z7758 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2517 113),Z3827⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z5798 u106 106),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,Z1830,(R Z2759 u62 62),Z4520⟩,⟨⟨(R u29 Z1044 29),(R (R Z7083 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2044,(R (R Z3047 u124 124) u127 127),(R Z4994 u103 103)⟩,⟨⟨Z1396,Z7562,Z1396,Z1396⟩,(R u60 Z2261 60),Z3542,(R Z5456 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5514 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u60 Z1422 60),(R (R Z7646 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2319 109),Z3641⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5666,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R (R Z1655 u80 80) u94 94),(R u49 Z2576 49),Z3886⟩,⟨⟨Z906,(R Z6782 u80 80),Z906,Z906⟩,Z1859,Z2817,(R Z4652 u106 106)⟩,⟨⟨(R Z1173 u24 24),Z7393,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z2133 u106 106),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z5030 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5537,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1447,(R (R Z7668 u24 24) u88 88),Z1447,Z1447⟩,Z2435,Z3707⟩,⟨⟨(R u79 Z545 79),(R Z5710 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1761 u66 66),Z2628,(R Z4286 u106 106)⟩,⟨⟨Z980,(R (R (R Z6828 u24 24) u64 64) u88 88),Z980,Z980⟩,Z1924,Z2871,Z4955⟩,⟨⟨(R u93 Z1293 93),(R Z7436 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2220,Z3339,Z5364⟩⟩,⟨⟨⟨Z175,Z5573,Z175,Z175⟩,⟨(R u29 Z1475 29),(R Z7711 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2505 49),Z3762⟩,⟨⟨Z584,Z5739,Z584,Z584⟩,Z1818,(R u49 Z2682 49),Z4450⟩,⟨⟨(R Z1015 u24 24),Z6859,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1999,(R u126 Z2979 126),Z4974⟩,⟨⟨Z1368,(R (R Z7501 u24 24) u88 88),Z1368,Z1368⟩,Z2243,Z3489,Z5426⟩⟩,⟨⟨⟨Z300,(R Z5626 u103 103),Z300,Z300⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7778,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2523 49),Z3854⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5817 u103 103) u106 106),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,Z1834,Z2770,(R Z4528 u106 106)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7114 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u8 Z2048 8),(R u60 Z3054 60),Z4998⟩,⟨⟨Z1404,(R (R Z7574 u24 24) u88 88),Z1404,Z1404⟩,Z2275,Z3575,Z5468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1427,(R (R Z7652 u24 24) u88 88),Z1427,Z1427⟩,(R u45 Z2331 45),Z3649⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z5674,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2589 49),Z4078⟩,⟨⟨Z927,Z6800,Z927,Z927⟩,Z1863,(R (R Z2837 u103 103) u127 127),Z4680⟩,⟨⟨(R Z1195 u88 88),(R Z7416 u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2162 u10 10),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5037 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5547,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1460,(R (R Z7674 u24 24) u88 88),Z1460,Z1460⟩,(R Z2459 u64 64),Z3718⟩,⟨⟨(R u79 Z550 79),(R Z5717 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1770,(R u60 Z2646 60),Z4352⟩,⟨⟨Z986,Z6839,Z986,Z986⟩,Z1953,Z2878,(R Z4959 u106 106)⟩,⟨⟨(R Z1328 u10 10),(R Z7453 u80 80),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2225,Z3353,Z5368⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z5594,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u93 Z1490 93),Z7733,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2509 113),Z3793⟩,⟨⟨(R u74 Z595 74),(R Z5763 u103 103),(R u74 Z595 74),(R u74 Z595 74)⟩,Z1822,(R u113 Z2719 113),(R Z4482 u103 103)⟩,⟨⟨Z1029,Z6867,Z1029,Z1029⟩,Z2032,(R u63 (R u60 Z3004 60) 63),Z4982⟩,⟨⟨Z1377,(R (R Z7505 u24 24) u88 88),Z1377,Z1377⟩,(R u60 Z2248 60),Z3506,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R Z5634 u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1590 93),Z7799,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2529 49),Z3861⟩,⟨⟨(R u8 Z797 8),(R Z5824 u103 103),(R u8 Z797 8),(R u8 Z797 8)⟩,Z1838,(R u126 Z2775 126),Z4538⟩,⟨⟨Z1095,Z7156,Z1095,Z1095⟩,Z2067,(R u60 Z3062 60),(R Z5005 u106 106)⟩,⟨⟨Z1409,(R (R Z7633 u24 24) u88 88),Z1409,Z1409⟩,(R (R Z2291 u106 106) u124 124),Z3613,Z5475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5526,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u60 Z1431 60),(R (R Z7658 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2384 45),Z3675⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z5683 u103 103),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2603 113),(R Z4096 u106 106)⟩,⟨⟨Z936,(R (R Z6818 u24 24) u88 88),Z936,Z936⟩,Z1867,Z2841,Z4940⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z7426 u24 24) u80 80) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2199,(R u126 Z3306 126),Z5047⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5559 u103 103) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1464 u124 124),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,Z2469,Z3733⟩,⟨⟨(R u79 Z557 79),Z5721,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1789,Z2667,(R Z4392 u103 103)⟩,⟨⟨Z993,Z6846,Z993,Z993⟩,(R u70 Z1966 70),Z2893,Z4966⟩,⟨⟨Z1335,(R Z7466 u80 80),Z1335,Z1335⟩,Z2232,Z3395,(R Z5398 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5601 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u29 Z1502 29),Z7742,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2513 113),Z3811⟩,⟨⟨(R u74 Z606 74),(R Z5790 u103 103),(R u74 Z606 74),(R u74 Z606 74)⟩,Z1826,Z2734,Z4496⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z7070 u24 24) u80 80) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2038,(R u63 Z3018 63),Z4987⟩,⟨⟨Z1389,(R (R Z7509 u24 24) u88 88),Z1389,Z1389⟩,Z2253,Z3530,(R Z5446 u103 103)⟩⟩,⟨⟨⟨(R u8 Z371 8),Z5653,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R Z1627 u24 24),Z7813,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2550 113),Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5853,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1851,Z2783,Z4576⟩,⟨⟨(R u70 Z1140 70),(R (R Z7320 u24 24) u88 88),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R (R Z2078 u72 72) u103 103),(R u60 Z3072 60),(R Z5013 u103 103)⟩,⟨⟨Z1413,(R (R Z7637 u24 24) u88 88),Z1413,Z1413⟩,(R u45 Z2297 45),Z3617,(R Z5488 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1419,(R (R Z7643 u24 24) u88 88),Z1419,Z1419⟩,(R u45 Z2306 45),Z3633⟩,⟨⟨(R (R u8 Z378 8) u24 24),Z5658,(R (R u8 Z378 8) u24 24),(R (R u8 Z378 8) u24 24)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z7832 u64 64),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u113 Z2556 113),Z3883⟩,⟨⟨Z894,Z6746,Z894,Z894⟩,Z1856,Z2797,(R Z4630 u103 103)⟩,⟨⟨(R Z1170 u24 24),Z7373,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u45 Z2084 45),(R u126 Z3195 126),Z5024⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5534 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1442,(R (R Z7665 u24 24) u88 88),Z1442,Z1442⟩,(R u109 Z2409 109),Z3688⟩,⟨⟨Z542,Z5698,Z542,Z542⟩,Z1736,(R u113 Z2615 113),Z4108⟩,⟨⟨Z969,(R (R Z6823 u24 24) u88 88),Z969,Z969⟩,(R u109 Z1905 109),Z2867,Z4952⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2212,Z3333,Z5347⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5567 u106 106),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u29 Z1471 29),Z7705,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2485 u80 80) u110 110),Z3759⟩,⟨⟨Z572,(R Z5732 u106 106),Z572,Z572⟩,(R Z1814 u103 103),(R Z2678 u124 124),Z4428⟩,⟨⟨Z1004,Z6854,Z1004,Z1004⟩,Z1987,(R u113 Z2933 113),(R Z4971 u103 103)⟩,⟨⟨(R u74 Z1353 74),(R (R Z7489 u24 24) u88 88),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2240,Z3470,Z5420⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5613,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7769,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2518 113),Z3829⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5802,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,Z1831,(R Z2760 u62 62),(R Z4522 u103 103)⟩,⟨⟨(R u29 Z1057 29),Z7084,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u8 Z2045 8),(R (R Z3048 u124 124) u127 127),(R Z4995 u106 106)⟩,⟨⟨Z1400,(R (R Z7567 u24 24) u88 88),Z1400,Z1400⟩,(R u60 Z2262 60),Z3543,(R Z5457 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5515,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u60 Z1423 60),(R (R Z7648 u24 24) u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2322 109),Z3642⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5667,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R u49 Z2578 49),Z4066⟩,⟨⟨Z907,Z6793,Z907,Z907⟩,Z1860,Z2820,(R Z4656 u106 106)⟩,⟨⟨Z1186,(R (R (R Z7399 u24 24) u80 80) u88 88),Z1186,Z1186⟩,Z2150,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5031 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5538,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1450,(R (R Z7669 u24 24) u88 88),Z1450,Z1450⟩,(R Z2456 u64 64),Z3708⟩,⟨⟨Z546,Z5711,Z546,Z546⟩,(R (R Z1762 u66 66) u106 106),(R u60 Z2633 60),Z4296⟩,⟨⟨Z983,Z6829,Z983,Z983⟩,Z1936,Z2872,Z4956⟩,⟨⟨(R u93 Z1299 93),(R Z7437 u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2222,Z3341,(R Z5365 u103 103)⟩⟩,⟨⟨⟨Z176,Z5577,Z176,Z176⟩,⟨(R u29 Z1477 29),Z7716,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2506 113),Z3763⟩,⟨⟨(R Z591 u10 10),Z5743,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1819,(R u113 Z2708 113),Z4452⟩,⟨⟨Z1023,Z6861,Z1023,Z1023⟩,Z2001,(R u126 Z2990 126),Z4975⟩,⟨⟨Z1369,(R (R Z7502 u24 24) u88 88),Z1369,Z1369⟩,(R u60 Z2245 60),Z3491,Z5432⟩⟩,⟨⟨⟨(R u8 Z310 8),(R Z5627 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1580 93),Z7780,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2525 49),Z3858⟩,⟨⟨(R u8 Z794 8),(R (R Z5818 u103 103) u106 106),(R u8 Z794 8),(R u8 Z794 8)⟩,Z1835,(R u126 Z2771 126),Z4532⟩,⟨⟨(R u93 Z1082 93),(R (R Z7116 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u8 Z2049 8),(R u60 Z3055 60),Z5002⟩,⟨⟨Z1406,(R (R Z7576 u24 24) u88 88),Z1406,Z1406⟩,Z2277,Z3589,Z5469⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5522,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u60 Z1428 60),(R (R Z7653 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2334 45),Z3651⟩,⟨⟨(R u74 Z488 74),Z5676,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2590 49),Z4080⟩,⟨⟨(R Z930 u66 66),(R (R Z6806 u24 24) u88 88),(R Z930 u66 66),(R Z930 u66 66)⟩,Z1864,(R (R Z2838 u103 103) u127 127),Z4694⟩,⟨⟨(R Z1196 u88 88),(R Z7421 u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2189,(R u63 (R Z3237 u61 61) 63),(R Z5038 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5551 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1461 u124 124),(R (R Z7676 u24 24) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R Z2460 u64 64),Z3719⟩,⟨⟨(R u79 Z551 79),(R Z5718 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1786,(R u60 Z2648 60),Z4374⟩,⟨⟨Z989,Z6840,Z989,Z989⟩,(R u70 Z1954 70),Z2880,Z4960⟩,⟨⟨Z1329,(R Z7454 u80 80),Z1329,Z1329⟩,Z2229,Z3357,Z5377⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5598,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u93 Z1493 93),Z7734,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3794⟩,⟨⟨Z599,(R Z5764 u103 103),Z599,Z599⟩,Z1823,(R u113 Z2720 113),(R Z4484 u103 103)⟩,⟨⟨Z1035,(R Z6873 u64 64),Z1035,Z1035⟩,Z2033,(R u63 (R u60 Z3005 60) 63),(R Z4983 u103 103)⟩,⟨⟨Z1380,(R (R Z7506 u24 24) u88 88),Z1380,Z1380⟩,Z2249,Z3512,Z5437⟩⟩,⟨⟨⟨(R u8 Z358 8),Z5638,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z7801,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2530 49),Z3863⟩,⟨⟨(R (R Z800 u14 14) u15 15),(R Z5828 u103 103),(R (R Z800 u14 14) u15 15),(R (R Z800 u14 14) u15 15)⟩,Z1847,(R u126 Z2777 126),(R Z4560 u103 103)⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z7299 u80 80),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,Z2068,(R u60 Z3066 60),Z5006⟩,⟨⟨Z1410,(R (R Z7634 u24 24) u88 88),Z1410,Z1410⟩,(R (R Z2292 u106 106) u124 124),Z3614,(R (R Z5481 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5527,Z88,Z88⟩,⟨(R u60 Z1432 60),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u63 (R u45 Z2385 45) 63),Z3677⟩,⟨⟨Z512,(R Z5688 u106 106),Z512,Z512⟩,Z1712,(R u113 Z2604 113),Z4100⟩,⟨⟨Z941,(R (R Z6819 u24 24) u88 88),Z941,Z941⟩,Z1868,Z2846,Z4941⟩,⟨⟨Z1200,(R (R (R Z7427 u24 24) u80 80) u88 88),Z1200,Z1200⟩,Z2203,Z3310,Z5329⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5560 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1465 u124 124),(R (R Z7685 u24 24) u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2478,Z3735⟩,⟨⟨Z562,(R (R Z5725 u103 103) u106 106),Z562,Z562⟩,Z1799,Z2670,Z4402⟩,⟨⟨Z997,(R Z6847 u64 64),Z997,Z997⟩,(R u70 Z1969 70),(R Z2916 u61 61),Z4967⟩,⟨⟨(R u74 Z1336 74),(R (R Z7467 u64 64) u80 80),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2235,Z3397,Z5403⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5602,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u29 Z1505 29),(R Z7747 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2514 113),Z3813⟩,⟨⟨(R u74 Z607 74),(R Z5791 u103 103),(R u74 Z607 74),(R u74 Z607 74)⟩,Z1827,Z2750,Z4498⟩,⟨⟨Z1039,(R Z7071 u80 80),Z1039,Z1039⟩,(R u8 Z2039 8),Z3041,Z4991⟩,⟨⟨Z1393,(R (R Z7510 u24 24) u88 88),Z1393,Z1393⟩,(R u60 Z2254 60),Z3533,Z5448⟩⟩,⟨⟨⟨(R (R u8 (R Z374 u6 6) 8) u24 24),Z5654,(R (R u8 (R Z374 u6 6) 8) u24 24),(R (R u8 (R Z374 u6 6) 8) u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7814 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2551 113),Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6305 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1852,Z2787,(R Z4592 u103 103)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R Z7332 u24 24) u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R (R Z2079 u72 72) u103 103),(R (R u60 Z3073 60) u64 64),Z5016⟩,⟨⟨Z1414,(R (R Z7638 u24 24) u88 88),Z1414,Z1414⟩,(R u45 Z2298 45),Z3618,Z5494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u60 Z1420 60),(R (R Z7644 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R u45 Z2312 45) u61 61),Z3635⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u24 24),Z5659,(R (R u8 (R Z379 u6 6) 8) u24 24),(R (R u8 (R Z379 u6 6) 8) u24 24)⟩,⟨Z1639,(R Z7852 u64 64),Z1639,Z1639⟩,(R u113 Z2557 113),Z3884⟩,⟨⟨Z900,Z6777,Z900,Z900⟩,Z1857,(R u63 Z2805 63),(R Z4632 u103 103)⟩,⟨⟨(R Z1171 u24 24),Z7379,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2121 109),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z5025⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5535 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1444,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1444,Z1444⟩,(R u109 (R u79 Z2412 79) 109),Z3689⟩,⟨⟨(R u79 Z543 79),Z5708,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1759 u106 106),(R u113 Z2616 113),Z4262⟩,⟨⟨Z970,(R (R Z6825 u24 24) u88 88),Z970,Z970⟩,(R u109 Z1906 109),Z2868,Z4953⟩,⟨⟨(R u93 Z1287 93),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2217,Z3335,Z5352⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5568 u106 106),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1473 29),Z7706,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2487 u80 80) u110 110),Z3760⟩,⟨⟨Z582,(R Z5733 u106 106),Z582,Z582⟩,Z1815,(R Z2679 u124 124),(R Z4444 u106 106)⟩,⟨⟨Z1005,Z6856,Z1005,Z1005⟩,Z1989,Z2946,(R Z4972 u106 106)⟩,⟨⟨(R Z1355 u94 94),Z7490,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2241,Z3471,(R Z5423 u103 103)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5620,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u29 Z1564 29),Z7770,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2519 113),Z3830⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5803,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,Z1832,(R u126 Z2762 126),(R Z4524 u103 103)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7107 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u8 Z2046 8),(R Z3049 u124 124),Z4996⟩,⟨⟨Z1401,(R (R Z7571 u24 24) u88 88),Z1401,Z1401⟩,Z2264,Z3564,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5516,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1425,(R (R Z7650 u24 24) u88 88),Z1425,Z1425⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3644⟩,⟨⟨(R u65 Z446 65),Z5668,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R u49 Z2579 49),Z4074⟩,⟨⟨Z920,(R (R Z6794 u24 24) u88 88),Z920,Z920⟩,Z1861,(R (R Z2834 u103 103) u127 127),(R Z4660 u106 106)⟩,⟨⟨Z1190,(R Z7404 u80 80),Z1190,Z1190⟩,(R Z2159 u10 10),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5032 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5543 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1451,(R (R Z7671 u24 24) u88 88),Z1451,Z1451⟩,Z2457,Z3713⟩,⟨⟨Z547,Z5712,Z547,Z547⟩,(R (R Z1763 u66 66) u106 106),(R u60 Z2639 60),Z4322⟩,⟨⟨Z984,Z6830,Z984,Z984⟩,(R Z1946 u6 6),Z2874,Z4957⟩,⟨⟨Z1304,(R (R Z7443 u64 64) u80 80),Z1304,Z1304⟩,Z2223,Z3351,(R Z5366 u106 106)⟩⟩,⟨⟨⟨Z177,Z5587,Z177,Z177⟩,⟨(R (R u29 Z1483 29) u61 61),Z7730,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2507 113),Z3764⟩,⟨⟨(R u74 Z593 74),(R Z5753 u103 103),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1820,(R u113 Z2713 113),Z4470⟩,⟨⟨Z1024,(R Z6862 u64 64),Z1024,Z1024⟩,Z2002,(R (R Z2996 u106 106) u124 124),Z4979⟩,⟨⟨Z1370,(R (R Z7503 u24 24) u88 88),Z1370,Z1370⟩,Z2246,Z3498,Z5433⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5628 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1581 93),Z7792,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2527 49),Z3859⟩,⟨⟨(R u8 Z795 8),(R (R Z5819 u103 103) u106 106),(R u8 Z795 8),(R u8 Z795 8)⟩,Z1836,Z2773,Z4534⟩,⟨⟨(R u93 Z1083 93),Z7148,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u8 Z2050 8),(R u60 Z3060 60),Z5003⟩,⟨⟨Z1407,Z7582,Z1407,Z1407⟩,Z2286,Z3591,(R Z5473 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5523,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u60 Z1429 60),(R (R Z7654 u24 24) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2382,Z3671⟩,⟨⟨(R u78 (R u74 Z491 74) 78),(R (R Z5680 u103 103) u106 106),(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,(R u113 (R u65 Z1701 65) 113),(R u49 Z2591 49),Z4088⟩,⟨⟨(R Z933 u66 66),Z6807,(R Z933 u66 66),(R Z933 u66 66)⟩,Z1865,(R (R Z2839 u103 103) u127 127),Z4696⟩,⟨⟨(R Z1197 u88 88),(R (R (R Z7423 u24 24) u80 80) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2197,(R u126 Z3304 126),Z5042⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5552 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1462 u124 124),(R (R Z7682 u24 24) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R Z2461 u64 64),Z3722⟩,⟨⟨(R u79 Z555 79),Z5719,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1787,Z2651,Z4378⟩,⟨⟨Z991,Z6841,Z991,Z991⟩,(R u70 Z1960 70),Z2883,Z4961⟩,⟨⟨(R Z1330 u10 10),(R Z7461 u80 80),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2230,Z3359,(R Z5392 u103 103)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z5599,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z7735,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u113 Z2511 113),Z3799⟩,⟨⟨Z601,Z5774,Z601,Z601⟩,Z1824,(R u113 Z2726 113),Z4492⟩,⟨⟨(R Z1036 u88 88),Z6879,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u8 Z2034 8),(R u63 (R u60 Z3006 60) 63),(R Z4984 u106 106)⟩,⟨⟨Z1382,(R (R Z7507 u24 24) u88 88),Z1382,Z1382⟩,(R u60 Z2250 60),Z3527,Z5438⟩⟩,⟨⟨⟨(R u8 Z360 8),Z5639,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z7806,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2532 49),Z3864⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1849,(R u126 Z2778 126),(R Z4564 u106 106)⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R Z7300 u80 80),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,Z2070,(R u60 Z3067 60),Z5007⟩,⟨⟨Z1411,(R (R Z7635 u24 24) u88 88),Z1411,Z1411⟩,(R Z2293 u124 124),Z3615,(R Z5482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5528,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u60 Z1433 60),(R (R Z7660 u24 24) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2393 45),Z3680⟩,⟨⟨Z522,(R Z5689 u106 106),Z522,Z522⟩,Z1723,(R u113 Z2605 113),Z4102⟩,⟨⟨Z959,(R (R Z6820 u24 24) u88 88),Z959,Z959⟩,Z1869,Z2852,(R Z4945 u106 106)⟩,⟨⟨Z1254,(R (R (R Z7428 u24 24) u80 80) u88 88),Z1254,Z1254⟩,Z2209,(R (R Z3315 u124 124) u127 127),Z5335⟩⟩,⟨⟨⟨Z141,(R Z5561 u103 103),Z141,Z141⟩,⟨(R u29 Z1468 29),Z7688,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2482 u110 110),Z3739⟩,⟨⟨Z565,(R Z5726 u103 103),Z565,Z565⟩,Z1800,Z2673,Z4404⟩,⟨⟨Z998,Z6848,Z998,Z998⟩,(R Z1971 u110 110),(R u113 Z2921 113),Z4968⟩,⟨⟨(R u74 Z1343 74),(R Z7470 u80 80),(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2237,Z3399,Z5408⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5603,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1553,Z7748,Z1553,Z1553⟩,(R u113 Z2515 113),Z3823⟩,⟨⟨Z611,(R Z5792 u103 103),Z611,Z611⟩,Z1828,(R Z2756 u62 62),Z4513⟩,⟨⟨(R Z1040 u88 88),(R Z7073 u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u8 Z2040 8),Z3045,Z4992⟩,⟨⟨Z1394,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1394,Z1394⟩,Z2255,Z3536,Z5450⟩⟩,⟨⟨⟨(R u8 (R Z375 u6 6) 8),(R Z5655 u103 103),(R u8 (R Z375 u6 6) 8),(R u8 (R Z375 u6 6) 8)⟩,⟨(R Z1629 u64 64),Z7827,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2553 113),Z3880⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6317 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1853,Z2791,(R Z4596 u106 106)⟩,⟨⟨Z1148,(R (R Z7336 u24 24) u88 88),Z1148,Z1148⟩,(R (R Z2080 u72 72) u103 103),(R (R u60 Z3074 60) u64 64),(R Z5021 u103 103)⟩,⟨⟨Z1416,(R (R Z7639 u24 24) u88 88),Z1416,Z1416⟩,(R u45 Z2299 45),Z3619,Z5495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z5513 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1421,(R (R Z7645 u24 24) u88 88),Z1421,Z1421⟩,(R u109 Z2318 109),Z3637⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5664 u103 103),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R u113 Z2558 113),Z3885⟩,⟨⟨Z905,(R (R (R Z6781 u24 24) u80 80) u88 88),Z905,Z905⟩,Z1858,(R u63 Z2807 63),(R Z4636 u103 103)⟩,⟨⟨(R Z1172 u24 24),Z7381,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2122 109),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z5029 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1445,(R (R Z7667 u24 24) u88 88),Z1445,Z1445⟩,(R u109 (R u79 Z2421 79) 109),Z3691⟩,⟨⟨(R u79 Z544 79),(R Z5709 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1760 u66 66) u106 106),(R u113 Z2617 113),Z4266⟩,⟨⟨Z979,(R (R Z6827 u24 24) u88 88),Z979,Z979⟩,(R Z1920 u103 103),Z2869,Z4954⟩,⟨⟨(R u93 Z1292 93),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2219,Z3337,Z5358⟩⟩,⟨⟨⟨Z165,Z5572,Z165,Z165⟩,⟨(R u29 Z1474 29),Z7710,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2491 49),Z3761⟩,⟨⟨Z583,Z5738,Z583,Z583⟩,(R Z1817 u103 103),(R Z2680 u124 124),Z4448⟩,⟨⟨Z1009,Z6857,Z1009,Z1009⟩,Z1998,(R u60 Z2962 60),Z4973⟩,⟨⟨Z1360,Z7495,Z1360,Z1360⟩,Z2242,Z3488,Z5425⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R Z5625 u103 103) u106 106),(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R u70 (R Z296 u66 66) 70) u72 72)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7776,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2521 113),Z3835⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5807,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,Z1833,(R u126 Z2769 126),(R Z4526 u106 106)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7111 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2047,(R (R Z3050 u124 124) u127 127),Z4997⟩,⟨⟨Z1402,(R (R Z7572 u24 24) u88 88),Z1402,Z1402⟩,Z2273,Z3566,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u60 Z1426 60),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2330 45),Z3645⟩,⟨⟨(R u65 Z447 65),(R Z5672 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2587 49),Z4076⟩,⟨⟨Z922,Z6795,Z922,Z922⟩,Z1862,(R Z2835 u127 127),Z4676⟩,⟨⟨Z1193,(R (R (R Z7411 u24 24) u80 80) u88 88),Z1193,Z1193⟩,(R Z2160 u10 10),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5036 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5546,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1456,(R (R (R Z7672 u24 24) u64 64) u88 88),Z1456,Z1456⟩,(R Z2458 u64 64),Z3716⟩,⟨⟨Z548,Z5713,Z548,Z548⟩,Z1765,(R u60 Z2645 60),Z4326⟩,⟨⟨Z985,Z6833,Z985,Z985⟩,(R Z1948 u6 6),Z2877,(R Z4958 u103 103)⟩,⟨⟨Z1307,(R Z7446 u80 80),Z1307,Z1307⟩,Z2224,Z3352,Z5367⟩⟩,⟨⟨⟨Z187,Z5593,Z187,Z187⟩,⟨(R u93 Z1489 93),(R Z7732 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2508 113),Z3765⟩,⟨⟨(R u74 Z594 74),(R Z5762 u103 103),(R u74 Z594 74),(R u74 Z594 74)⟩,Z1821,(R u113 Z2714 113),Z4472⟩,⟨⟨Z1025,Z6863,Z1025,Z1025⟩,Z2030,Z2999,Z4980⟩,⟨⟨Z1375,(R (R Z7504 u24 24) u88 88),Z1375,Z1375⟩,Z2247,Z3505,(R Z5435 u103 103)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5633 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z7797,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u49 Z2528 49),Z3860⟩,⟨⟨Z796,(R Z5823 u103 103),Z796,Z796⟩,Z1837,(R u126 Z2774 126),Z4536⟩,⟨⟨Z1091,Z7150,Z1091,Z1091⟩,Z2051,(R u60 Z3061 60),(R Z5004 u103 103)⟩,⟨⟨Z1408,Z7628,Z1408,Z1408⟩,(R (R Z2289 u106 106) u124 124),Z3595,(R Z5474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5525 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1430,(R (R Z7656 u24 24) u88 88),Z1430,Z1430⟩,(R u45 Z2383 45),Z3672⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z5682 u103 103),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2602 113),(R Z4092 u103 103)⟩,⟨⟨(R Z934 u66 66),Z6812,(R Z934 u66 66),(R Z934 u66 66)⟩,Z1866,Z2840,Z4939⟩,⟨⟨(R Z1198 u88 88),(R (R (R Z7424 u24 24) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2198,(R u126 Z3305 126),Z5043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5555,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1463 u124 124),(R (R Z7683 u24 24) u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,Z2467,Z3729⟩,⟨⟨(R u79 Z556 79),Z5720,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1788,Z2660,(R Z4390 u103 103)⟩,⟨⟨Z992,Z6842,Z992,Z992⟩,(R u70 Z1963 70),(R Z2889 u88 88),Z4962⟩,⟨⟨(R Z1333 u10 10),(R Z7464 u80 80),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2231,Z3392,(R Z5397 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5600 u103 103),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u29 Z1501 29),Z7739,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),Z3810⟩,⟨⟨(R u74 Z605 74),(R (R Z5789 u103 103) u106 106),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1825,(R Z2731 u125 125),Z4494⟩,⟨⟨(R Z1037 u88 88),(R Z7068 u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2035,(R u60 Z3009 60),Z4986⟩,⟨⟨Z1383,(R (R Z7508 u24 24) u88 88),Z1383,Z1383⟩,(R u60 Z2252 60),Z3528,Z5444⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5643,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1606,(R Z7807 u64 64),Z1606,Z1606⟩,(R u113 Z2549 113),Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1850,(R u126 Z2780 126),Z4568⟩,⟨⟨(R u70 Z1131 70),(R (R Z7308 u24 24) u88 88),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2073,(R u60 Z3068 60),Z5008⟩,⟨⟨Z1412,(R (R Z7636 u24 24) u88 88),Z1412,Z1412⟩,(R (R Z2294 u106 106) u124 124),Z3616,(R Z5483 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5532,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1440,(R (R Z7661 u24 24) u88 88),Z1440,Z1440⟩,(R u63 (R u45 Z2394 45) 63),Z3684⟩,⟨⟨(R u79 Z539 79),Z5693,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1733,(R u113 Z2612 113),Z4104⟩,⟨⟨Z960,(R (R Z6821 u24 24) u88 88),Z960,Z960⟩,Z1870,(R (R Z2864 u24 24) u64 64),Z4946⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2210,Z3318,Z5340⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5562 u103 103),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u29 Z1469 29),Z7691,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2483 u80 80) u110 110),Z3756⟩,⟨⟨Z570,(R Z5727 u103 103),Z570,Z570⟩,(R Z1812 u103 103),(R Z2675 u124 124),Z4406⟩,⟨⟨Z999,Z6849,Z999,Z999⟩,Z1983,(R u113 Z2927 113),Z4969⟩,⟨⟨(R u74 Z1347 74),(R Z7472 u80 80),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2238,Z3434,Z5418⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5604,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1554 29),Z7752,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2516 113),Z3826⟩,⟨⟨(R Z616 u80 80),(R Z5796 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1829,(R Z2758 u62 62),Z4515⟩,⟨⟨(R Z1041 u88 88),(R Z7080 u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u8 Z2043 8),(R (R Z3046 u124 124) u127 127),Z4993⟩,⟨⟨Z1395,Z7516,Z1395,Z1395⟩,(R u60 Z2258 60),Z3540,Z5454⟩⟩,⟨⟨⟨(R (R u8 (R Z376 u6 6) 8) u24 24),(R Z5656 u106 106),(R (R u8 (R Z376 u6 6) 8) u24 24),(R (R u8 (R Z376 u6 6) 8) u24 24)⟩,⟨(R (R Z1630 u24 24) u64 64),Z7828,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6321 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1854,(R u63 Z2795 63),Z4608⟩,⟨⟨Z1167,(R (R Z7339 u24 24) u88 88),Z1167,Z1167⟩,(R (R Z2081 u72 72) u103 103),(R (R u60 Z3075 60) u64 64),(R Z5022 u106 106)⟩,⟨⟨(R u60 Z1417 60),(R (R Z7640 u24 24) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2301 45),Z3620,Z5499⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18511 ok18511)
