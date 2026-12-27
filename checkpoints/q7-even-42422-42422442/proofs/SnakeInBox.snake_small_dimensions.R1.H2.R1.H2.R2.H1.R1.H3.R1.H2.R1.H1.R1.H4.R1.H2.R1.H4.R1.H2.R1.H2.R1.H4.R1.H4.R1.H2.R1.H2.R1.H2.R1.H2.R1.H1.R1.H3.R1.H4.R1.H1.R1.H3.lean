import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s8929 : Store4 := (node (node (node (node (node (lf 106663500726404) (lf 3514795) (lf 106663500726404) (lf 106663500726404)) (node (lf 62126769446959) (lf 123151745204240) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 918833285130879028) (lf 53331750395921) (lf 53331750395921)) (lf 139104127393965)) (node (node (lf 112711552835717) (lf 1335312) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512781245968695334) (lf 774704900902060060) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1810643) (lf 1135030259721961556) (lf 1810643) (lf 1810643)) (lf 8389566517)) (node (node (lf 10537312403) (lf 1134992876326060048) (lf 10537312403) (lf 10537312403)) (node (lf 8389107757) (lf 11543248940) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 140749299908630) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050138345532)) (node (node (lf 14765236364) (lf 1135001672419213328) (lf 14765236364) (lf 14765236364)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1153049061109858372) (lf 16577798375) (lf 16577798375)) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672337) (lf 5637668880) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352199) (lf 1008905279020630068) (lf 14564352199) (lf 14564352199)) (lf 1957999)) (node (node (lf 112161730035853) (lf 1008918477656555596) (lf 112161730035853) (lf 112161730035853)) (node (lf 4362543159) (lf 1008892084880785436) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1153018270757289992) (lf 6510321741) (lf 6510321741)) (lf 139104664461493)) (node (node (lf 12147925125) (lf 12080021520) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 13690830912) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8560118009296671146032) (lf 1990885) (lf 1990885)) (lf 140754468831452)) (node (node (lf 6510092317) (lf 4295344144) (lf 6510092317) (lf 6510092317)) (node (lf 57729796874309) (lf 1135001672419377196) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3457327))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1966257) (lf 8456241168) (lf 1966257) (lf 1966257)) (node (lf 16510501062) (lf 1080987063388209206) (lf 16510501062) (lf 16510501062)) (lf 131957436268774)) (node (node (lf 3288473609) (lf 10469212176) (lf 3288473609) (lf 3288473609)) (node (lf 11585104750432842235930) (lf 900805692213428252) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 8389369941) (lf 1153029265873731592) (lf 8389369941) (lf 8389369941)) (lf 138554908639412)) (node (node (lf 12349243528) (lf 16107044880) (lf 12349243528) (lf 12349243528)) (node (lf 1026932878649893058) (lf 123158993305676) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 1153052358302613552) (lf 1990891) (lf 1990891)) (lf 1720444884832075870)) (node (node (lf 129754184655012) (lf 138546786975760) (lf 129754184655012) (lf 129754184655012)) (node (lf 1679563) (lf 9298167914032467279916) (lf 1679563) (lf 1679563)) (lf 68727060930605) (lf 3359035))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 138546921832464) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843417) (lf 123153758814272) (lf 1843417) (lf 1843417)) (lf 16577896691)) (node (node (lf 14161191059) (lf 85765531074576) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 918820091528314908) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 140746615816200) (lf 14832738461) (lf 14832738461)) (lf 1693418338057388088)) (node (node (lf 237595) (lf 94562295316496) (lf 237595) (lf 237595)) (node (lf 15503794375) (lf 94562295332908) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 891820483728162884) (lf 16443580645) (lf 16443580645)) (lf 3449251)) (node (node (lf 35737416622125) (lf 918833285130780688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 131948912050222) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104396091621) (lf 3408193)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688721) (lf 138546787041296) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 98961684168756) (lf 62127843418129) (lf 62127843418129)) (lf 9298240007368016167084)) (node (node (lf 112711552966797) (lf 1335360) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 774704902110019612) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (lf 7852433461)) (node (node (lf 12147925139) (lf 85770362912784) (lf 12147925139) (lf 12147925139)) (node (lf 8389107741) (lf 524334) (lf 8389107741) (lf 8389107741)) (node (lf 15101296856) (lf 1153018272636338212) (lf 15101296856) (lf 15101296856)) (lf 141304224719069)) (node (node (lf 120956816359564) (lf 94566456066064) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729796874311) (lf 1008900880973873196) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1044943972181082182) (lf 16577847527) (lf 16577847527)) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 123151745286160) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577667271) (lf 8855446060660679245876) (lf 16577667271) (lf 16577667271)) (lf 69826572574767)) (node (node (lf 1140957193) (lf 123156241842260) (lf 1140957193) (lf 1140957193)) (node (lf 4362543157) (lf 810733699129049116) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 7305793433487435923464) (lf 8389402717) (lf 8389402717)) (lf 138554908754148)) (node (node (lf 99516339626117) (lf 524304) (lf 99516339626117) (lf 99516339626117)) (node (lf 1663171) (lf 688192) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1153022671488221232) (lf 1990887) (lf 1990887)) (lf 139104597410012)) (node (node (lf 6510092305) (lf 5637521424) (lf 6510092305) (lf 6510092305)) (node (lf 44535120437257) (lf 8265060173910305767468) (lf 44535120437257) (lf 44535120437257)) (lf 130857723322570) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1008916274136809488) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1135030259721961526) (lf 1777753) (lf 1777753)) (lf 13577312605488510795824)) (node (node (lf 5435957257) (lf 774704900767711248) (lf 5435957257) (lf 5435957257)) (node (lf 4362575925) (lf 918820090991345692) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 891787498379329544) (lf 8389369933) (lf 8389369933)) (lf 8523800631)) (node (node (lf 14496727176) (lf 94561087356944) (lf 14496727176) (lf 14496727176)) (node (lf 918844288368394372) (lf 131956428636256) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990851) (lf 1153055656837546032) (lf 1990851) (lf 1990851)) (lf 17249042656)) (node (node (lf 61026049810471) (lf 8456093712) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 1008905279020367918) (lf 1925323) (lf 1925323)) (lf 68726792233005) (lf 3506491))) (node (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 101167217803412) (lf 10469507100) (lf 101167217803412) (lf 101167217803412)) (node (lf 1777865) (lf 1008918473160163404) (lf 1777865) (lf 1777865)) (lf 16443662547)) (node (node (lf 14094074003) (lf 85766202163216) (lf 14094074003) (lf 14094074003)) (node (lf 4094074925) (lf 8855446047466539712540) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1153049057083326472) (lf 16980353181) (lf 16980353181)) (lf 1024123)) (node (node (lf 85837127663780156267462668) (lf 94563637493776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1892551) (lf 1008900880973807660) (lf 1892551) (lf 1892551)) (node (lf 16443613413) (lf 8560181070686570725444) (lf 16443613413) (lf 16443613413)) (lf 3260681)) (node (node (lf 26941189365777) (lf 1008905279020367888) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663175) (lf 1080987063388209198) (lf 1663175) (lf 1663175)) (lf 132507057823917) (lf 3547567)))) (node (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605713) (lf 109955995140112) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 1008905279020466228) (lf 1990867) (lf 1990867)) (lf 9298240007368015970476)) (node (node (lf 94568470126724) (lf 15033720928) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 14765670602) (lf 630578719991365640) (lf 14765670602) (lf 14765670602)) (lf 68727329169461)) (node (node (lf 10537312389) (lf 11543085072) (lf 10537312389) (lf 10537312389)) (node (lf 1441187618913452080) (lf 15033172014) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 7231952435987167510576) (lf 1892581) (lf 1892581)) (lf 139104664527069)) (node (node (lf 4362313745) (lf 98959536537616) (lf 4362313745) (lf 4362313745)) (node (lf 44535120453641) (lf 1008900880973955116) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 140753058463824) (lf 7584161865) (lf 7584161865)) (lf 3440941))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 1450156) (lf 131948912050192) (lf 1450156) (lf 1450156)) (node (lf 14497235142) (lf 9298167918430513791028) (lf 14497235142) (lf 14497235142)) (lf 16175194347)) (node (node (lf 3288473613) (lf 1080987066810892384) (lf 3288473613) (lf 3288473613)) (node (lf 1515700) (lf 85766202376220) (lf 1515700) (lf 1515700)) (node (lf 6510321693) (lf 882780299124572168) (lf 6510321693) (lf 6510321693)) (lf 138554908754100)) (node (node (lf 152833659912198) (lf 688144) (lf 152833659912198) (lf 152833659912198)) (node (lf 1728707) (lf 15033172032) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1153029268558086192) (lf 1892547) (lf 1892547)) (lf 1720444884832141422)) (node (node (lf 3154485291) (lf 123151745138704) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1008900880974118956) (lf 57729259970569) (lf 57729259970569)) (lf 1941613) (lf 3424565))) (node (node (node (lf 1188989884648439812) (lf 3359103) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1482805) (lf 138546787287056) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1080987063388209216) (lf 53332287332425) (lf 53332287332425)) (lf 141303419363505)) (node (node (lf 5436219409) (lf 85764994203664) (lf 5436219409) (lf 5436219409)) (node (lf 4362575917) (lf 1134992876326354972) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 8560181037701221892104) (lf 16980386013) (lf 16980386013)) (lf 16577872102)) (node (node (lf 14497022100) (lf 810742494416699408) (lf 14497022100) (lf 14497022100)) (node (lf 1026930679425286276) (lf 138553498501216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 1153056756349190192) (lf 1990819) (lf 1990819)) (lf 141304157569248)) (node (node (lf 11142328842871013457958) (lf 98959670804496) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 100344827939109294114947084) (lf 123151745204270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091627) (lf 3522875))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566636692) (lf 10469670940) (lf 134152566636692) (lf 134152566636692)) (node (lf 778315) (lf 8855446073854818779212) (lf 778315) (lf 778315)) (lf 2007157)) (node (node (lf 1220629) (lf 900805692213133328) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 1008892086894460956) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 792710505600253964) (lf 8523620447) (lf 8523620447)) (lf 1040507)) (node (node (lf 10537304204) (lf 1008900880973791248) (lf 10537304204) (lf 10537304204)) (node (lf 44535120453701) (lf 1080958476085477420) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1044942872669454404) (lf 16443547845) (lf 16443547845)) (lf 3277079)) (node (node (lf 62125695688749) (lf 1135006070465789968) (lf 62125695688749) (lf 62125695688749)) (node (lf 1958087) (lf 98960341909556) (lf 1958087) (lf 1958087)) (lf 139104396091597) (lf 3391821)))) (node (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446957) (lf 112155286831120) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 98964502741044) (lf 1728659) (lf 1728659)) (lf 9298240007367613317292)) (node (node (lf 112161729912964) (lf 123156241842222) (lf 112161729912964) (lf 112161729912964)) (node (lf 3825655861) (lf 85766202310684) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 792708306576998408) (lf 6510321749) (lf 6510321749)) (lf 139104664576181)) (node (node (lf 12147990677) (lf 376848) (lf 12147990677) (lf 12147990677)) (node (lf 1614019) (lf 15033172022) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 7305739412282139934768) (lf 1925349) (lf 1925349)) (lf 140754468896988)) (node (node (lf 6509797393) (lf 3624255504) (lf 6509797393) (lf 6509797393)) (node (lf 57729259986953) (lf 1080958476085624876) (lf 57729259986953) (lf 57729259986953)) (lf 128108541542600) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 16107577516) (lf 138546787123216) (lf 16107577516) (lf 16107577516)) (node (lf 16510550226) (lf 123151745286198) (lf 16510550226) (lf 16510550226)) (lf 16175194343)) (node (node (lf 5435957261) (lf 1080987068958376032) (lf 5435957261) (lf 5435957261)) (node (lf 417835) (lf 1008892084880850972) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 8560172030501967134728) (lf 6241820749) (lf 6241820749)) (lf 134706416615604)) (node (node (lf 14564139145) (lf 15033171984) (lf 14564139145) (lf 14564139145)) (node (lf 46734412161093) (lf 123158724870216) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1153051258790969392) (lf 1892515) (lf 1892515)) (lf 1720444884832141406)) (node (node (lf 90673421238059478307651596) (lf 131948911902736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 8855446056262632734764) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930637) (lf 3359031))) (node (node (node (lf 13422895236) (lf 3383707) (lf 13422895236) (lf 13422895236)) (node (lf 93091568025198314593337364) (lf 123153758814224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 1135030259721961536) (lf 6510288981) (lf 6510288981)) (lf 1153054011731837160)) (node (node (lf 1543675923) (lf 810733698323546128) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 85770363207708) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1044909887320621064) (lf 16980353229) (lf 16980353229)) (lf 1693418338862694456)) (node (node (lf 14497022088) (lf 94561624227856) (lf 14497022088) (lf 14497022088)) (node (lf 1646791) (lf 15033417824) (lf 1646791) (lf 1646791)) (node (lf 8929278100447367282850) (lf 1153055657374416952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17248944352)) (node (node (lf 1360147563827028010) (lf 98960341893136) (lf 1360147563827028010) (lf 1360147563827028010)) (node (lf 1062970472097464516) (lf 123151745286190) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057873069) (lf 3375425))) (node (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 123155772080156) (lf 65424633258023) (lf 65424633258023)) (node (lf 778267) (lf 1080987063388209236) (lf 778267) (lf 778267)) (lf 8389566549)) (node (node (lf 46732801187861) (lf 85767544340496) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 11543101484) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1153018271562596372) (lf 1843297) (lf 1843297)) (lf 14020088513050675216444)) (node (node (lf 14765236372) (lf 1080958476085461008) (lf 14765236372) (lf 14765236372)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 140750642348100) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 35737416622097) (lf 4295409680) (lf 35737416622097) (lf 35737416622097)) (node (lf 15973564614) (lf 1008905279020384308) (lf 15973564614) (lf 15973564614)) (lf 139104396091565) (lf 3375457)))))
set_option maxRecDepth 524288 in
private def p8929 : Prog := (q (q (ReplayFast.packedGroup 6 0x81c10140af81ce0cb2026c0c9009900660eb8018814b02e409840a183fe050200ac0ed02c5000e00980030029025e0de806d01a206fa03fc0b7017e01fa021c04303d101fe06182e8809b03340a9814d036a0442025c1b1009900d601a82a300fe0a8201ac08500f60a9a017c00f018d00ae0968129024e0ae2007c04b001e0172011c023005600bc01a8322809304dc07b4017802e0a1403382b0802f01ac034823c8023012400840098012005a048c27f00ce0ab2043c04900860002039c07300ce01ac14d4073846201a4125406f80d201ac118403d807a0b0c03982c0807b01bc01e4075829605140d5407380f6092a01ec03d048d01be042807f057d018605a80b904c100f603c8244805b00b40d1830c805b06840cf401d803a011402e402380560c94016832680330b5c01180730276080400581fd00c205b40208019007a021c03780cb0002089c11480f5045501be0fe8041001608b41178000807b008c039806103fa010401e820102da06040ce81fb001604ec16681e700de023c00c816d019601d41a8818b05b60bcc052809680eb05a40c8814f000101be030801903fa00f40ce81fb05de0bec18580b300de07940f68311023e0db2039c2cd00ca0244057402385aa01d405080a3059a019405c808b018a07dc0fc8369042204cc0818073004605e2039c0b9014603140fc8211026607dc0478073035e0baa039c1ef00e60b12081c11d03b20732050c3150172028c10a81d1018901d616a807505a60b34032808b017202440ed82190046040a00fc139008a007a03ac1e705a605bc04780650172076c03a80a1069e051c0b981ef06a2062c05240a182e205ac0dd81ef05bd01d615282af00ea0aa2018c0a1006206e2081c2c502060b4203ac18b037a05c4036807503c208140bb802f0325029617980a505e9047e0cc830a80e7062c1a8818702e60d3c08f817100e60b7a08fc1bd06260bc4036807480e705c405e82ec80b70da4039811f00b505ce0c18169041905be1728317062a0c6417b808f039505ae0b9816f02d505ce0b982ee8347068c190419f833e0c22105c21304160c12109c0ab014e0c3a039c09300e502be0ec82bd05520aec08e8083015d08360a2819080e706f40d98072815f0d44057835483330294188417d833206d2012c13702fa03c4012420b81520bfa031c19900c606d20ddc2e3014a0b92081c1030375026e004809a82e705cc18e41af828e06bc18e41e784160b94044831483b707541a541d9855e06cc15e40f9826e05f407c412f83320dcc0d540f5825e03d20e5c18b039607641a841cb82e2062c1a7818306a105ee106817b05ed034e09b80d282f701fc03d82e481a705f40e5407583ce01d2039c36901a601cc0ed402581f203dc007802482af056c0ac819681eb040c041818b01e9047615d818b055103ce08e80f302ad058e06f833282a3012c00e805c815f058c0a881b4814306cc0bd407380e6073204fc213021901d604f807480e702bc03980a0843302a4157421781520b1a0bcc1790635085603f808b05f505ae0b882ea81e703cc0b54213824603fa106c07f010a0b6a0e8c1f904220742105c08b010a0bba0e8c0b9039e0c7a099c16f026506be0b8834e835306340c78156810301fc04041818276071a04fc36903a2073408f809f03b505e605c81ce810f06041bb407d810e020412c807d0519020603c808104bd021e129826f010e09a2005c061001607f20bac17902ea055a0d3c1a70352055a031c14b028a06ba00fc01f00c503861ae833701c20d8a103c0eb01d20cea101c35f066203bc1b04201827607220fec13b00bd01be05a807900dd07ee09d820880df01b403741eb830a0d4a0f4c1070075078e00380168383011c02e415182960542099c133038105ee0c581cc82ef01b403e806e818304cc0604097816a025c0fc80c4812f078c0f5806f015e025a08ec17b02ee055a07ac1e90326047407a82068377062c0dd41f5827a016a0dfc18b03a104c610e81be817b04c405e41e9842a074207ac1e901e907ce0cd81ae83e3086410880bc839f04c40cf81be836f06dc018c0310435016e0d981ce807f024c0ed401b817604bc00d803f00b503ee07d812483df011c09c805e837706ec1b54195832a0642060c1bb0181016e02c805a839b06f40e641cf837a073a05ec1bb017906fe0dd81be838306ec0e041d1837a07420f6c20d03d907a610981fc81a7085c0f740c7818e034a0efc13706dd02c60ef80b1040207ca07cc0f101f1077607880fe83b7085c0f880b08363077410181da81ab031c06a415182a20642013c005004d06b60ac8166830f02e405980b505c106160d881490359051e0c38147030907660a28147032101de03b81bd03d1034610f80b103f607d2019c0c701a100c60ec820a805700ac01980310679066e0cd8124818303040b981c086d704cc0b7836a86ef04dc0e441ff86d207fa1bac1990355078e10981e2804704e401140618276018205ec1a1017a06fa0c1c1690305085610a819286e705140da4215842a085c102437186d2083a1b7c1810395087610e80c483d7084c0f540cb81960334092436d8126025a10ec21103f10826023805e83d3074410e820903d1079e10b81e686d7064c0e082070423084c1084369842e08521b3c215042e07da011c02300c1) (ReplayFast.packedGroup 5 0x5c03480670006009c12c8277050e06f4134801b04fd005e007802b007a009c11d82b305460a9c09e8101006a01b415680770312020c0898115013e005a01ec06b004e08cc03e8234801f00f4007802500d2019c02c8003004e029c12c827700fe06f4107827f007e09a201ec00f00d2019c02c8003004e096413b828d027a02fc13f809704d1003e01e800f047d00f60138061022e000c024803d00820314023404181a6067402040618006012409f808f00f601840ea8047034a07aa030c0f1000604fc09b81d7038e07240ad81f2809308dc03582aa808f0ad40358240807b0244034806b0471009e013824300d20a42013c06700d60ada001c0950005007e126800f80ce0a72001c0030492000c0248307001e0c0409481010606020417e400f803e019c15540038092092c033829b007607ec09f81d3038207bc0238039004e003c006808d007a0d0c194833f06820d3400182cb019e0b22024c061009201ac132404980c201ac02481fb00d208d2024c06b00c209c413980b904d60124133406180d60184037800b00d208da037c06100d601a411b827d003e09e413a80a9010a007412a406180d6018400e81fb00d20224119406180de01ac01d8061011601cc03c825b04ae01241314073811601cc0e0804703de00e4013800d00a20274051819d0149022e130828301160a62044c24300fb022c11c402d805a0d5a02dc0bb0112016c0fb407b80f601f2040c117010500fe036803e80f7020403d401b80da006a045c0a903ea0d9c044c0b50185021605c80c0803702fc02c80930035020e09e80a080f701ec17c808905b101ee041807b05cd02060458081010a0b72057c14906e5021e08d8086813f035c04f40a785120a3c05e827680e704ac0938294809b038400a80af06b101060fa81b3014e06da00ec073003a00e6000804103d1007e00f8038807705441048047024200ec0004049839e0dc40fa402182fe077c09b80f901e201240cd815d0042012c02680d501b20772065c15d0065030606080790439002e00581fd0083010400040c98286048404340c5825607c40fa403981e204e4000803902490136062804c80bf031402f404b818a012a01bc0c5006d004e06280128003031400040b3840602cc1b280ed0671031611080c500d6088a062c0c5044900560748014809b012c02640c782320152062c119029e05540da80b1821e04840a140978126025a00dc0b10035030e03c80c4810f035c086404d809a03ca02fc04d010d012e02681a8806f01340ba4013809a069a000c04d0001000e00980370096000a01cc03900bd028605081f4816f038c077832a8167)) (q (ReplayFast.packedGroup 4 0x2406d810901fa03ec0e281c3032e055c0b34009803600240038119004a046c08881210246041407f818d031e012c01b801302b2057c0e4819500e2007c00780290046013c015803c8013001c08d8119015e018c085812f02fa010c02f81fb0036058400080270066013c04c8015002200d401d8028800f002406480068013001c0a180b1026a02bc1ba800900be02b4018400980a6031c004809d0159001e0108041000e000400b81e280830104056805480430084020c04100be014a020c043000200140e0804c801f011c0248057007201040078044809b006401f403b8076006200ac051009a005405b4051809a014407580dd0669014619780e506b5009602c8024804f010c028809b000100660128065004d000e001801880b3000c10b405780060a02024c00304d9011e001828a808b000c13d40418006097201fc003049d00f600182ce8073000c14b403580060a4a018c1e300ad00b60d98165006100ae1a4834501be0d1a013c003053d00860568056801702b4015800b0042009a015c00b03a5009e00181850059007e00f800302f5009600182cc8043000c105401f80060a2c12e807904d9007600180b3059d006e0108024800700740014017820e021a007c0ab00b5000e00780030072011402e8005015a0142007c01f001e) (ReplayFast.packedGroup 2 0x381190002002c02640018012001c08981190236000c002804300be0274000800d03820062004c007023200fa001c0250006012401c8057006a00b41284005800e046c08c800903a6061403a8043000206b402681ef038200bc002801c8013001c08c800903f6002a004c0070236006c06580070236)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok8929 : (runProg 5 (evenMask 217) (s8929,get4 s8929 0) p8929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h76 h79 h80 h84 h103 h104 h106 h107 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u103 Z2419 103) 107) 109)
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u71 := (R (R (R u79 (R (R Z772 u75 75) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z773 u75 75) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u67 := (R u103 (R u79 (R u71 Z344 71) 79) 103)
  have good : Claims4 f s8929 := ⟨⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3763,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1210,(R (R Z4844 u72 72) u91 91),Z1210,Z1210⟩,⟨Z2045,(R Z5599 u96 96),Z2045,Z2045⟩,Z2780⟩,⟨⟨Z292,(R (R (R Z3986 u20 20) u72 72) u84 84),Z292,Z292⟩,⟨(R Z1382 u31 31),(R Z5088 u87 87),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2314 109),(R Z5845 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u76 Z486 76),(R Z4766 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1509 29),(R (R (R Z5316 u20 20) u84 84) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),(R (R Z7342 u64 64) u75 75),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z4811 u72 72),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z7758 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1217,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1217,Z1217⟩,⟨(R u107 Z2217 107),(R Z5633 u106 106),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z2787⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4602,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u60 Z1420 60),(R Z5110 u87 87),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),(R Z6828 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z2990⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4786 u20 20) u72 72) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5364 u20 20) u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z7637,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4815 u72 72) u87 87) u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1830,(R Z5462 u96 96),Z1830,Z1830⟩,(R u113 Z2708 113),Z3540⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (R (R Z4858 u72 72) u96 96) u127 127),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R Z5698 u91 91),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4752 u20 20) u72 72) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R u29 Z1483 29) u31 31),(R Z5138 u96 96),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R u45 Z2335 45),(R Z6847 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R (R Z4795 u20 20) u72 72) u84 84),(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,⟨(R Z1759 u106 106),(R (R Z5385 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2515 113),(R Z7684 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z4824 u72 72) u87 87),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5501,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2749,Z3589⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1348,(R (R Z4903 u72 72) u127 127),Z1348,Z1348⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z5746 u96 96) u127 127),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z4756 u72 72) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),(R Z5158 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4802 u72 72) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u103 Z1797 103),(R (R Z5420 u87 87) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),(R Z7733 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3333⟩,⟨⟨Z1203,(R Z4829 u72 72),Z1203,Z1203⟩,⟨(R Z1974 u104 104),(R (R Z5538 u87 87) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2771,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1211,(R (R Z4847 u72 72) u91 91),Z1211,Z1211⟩,⟨Z2046,(R (R Z5601 u96 96) u106 106),Z2046,Z2046⟩,Z2782⟩,⟨⟨Z293,(R (R (R Z4270 u20 20) u84 84) u96 96),Z293,Z293⟩,⟨Z1413,(R Z5091 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z488 76),(R (R Z4767 u72 72) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1510 29),(R (R (R (R Z5329 u20 20) u84 84) u87 87) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z7511 u64 64),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3196⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R Z4812 u72 72) u127 127),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨Z1824,(R Z5449 u91 91),Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z7770 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1221,(R (R Z4854 u72 72) u96 96),Z1221,Z1221⟩,⟨(R u107 Z2223 107),Z5643,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z2796⟩,⟨⟨(R u16 Z364 16),(R Z4654 u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u60 Z1426 60),(R Z5116 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6839,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z502,(R (R (R (R Z4788 u20 20) u72 72) u84 84) u96 96),Z502,Z502⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5366 u20 20) u84 84) u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7642 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4819 u72 72) u87 87) u106 106),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1831,Z5476,Z1831,Z1831⟩,(R (R Z2731 u85 85) u125 125),Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z4863 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,(R Z5700 u91 91),Z2242,Z2242⟩,(R Z2864 u64 64)⟩,⟨⟨(R u16 Z371 16),(R Z4753 u72 72),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1501 29),(R Z5139 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z6848 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u60 Z3006 60)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R Z4799 u72 72) u87 87),(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨(R Z1760 u106 106),(R (R Z5408 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2518 113),(R Z7686 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z1161,(R (R (R Z4825 u72 72) u87 87) u127 127),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5516 u87 87),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2754,Z3595⟩⟩,⟨⟨⟨Z267,Z3883,Z267,Z267⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R (R Z5077 u20 20) u84 84) u96 96),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5797 u106 106),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),(R (R Z4757 u72 72) u96 96),(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u29 Z1505 29),Z5183,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),(R Z6873 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z696,(R (R Z4806 u72 72) u106 106),Z696,Z696⟩,⟨(R u107 (R u103 Z1808 103) 107),(R Z5426 u87 87),(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,⟨(R u113 Z2553 113),Z7735,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3355⟩,⟨⟨Z1204,(R Z4833 u72 72),Z1204,Z1204⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5577 u87 87),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z2773,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1215,(R (R Z4849 u72 72) u96 96),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z5603 u96 96),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,Z2784⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4294 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z6723 u104 104),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z2965⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4784 u20 20) u72 72) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1628 u31 31) u64 64),(R (R (R Z5335 u20 20) u84 84) u87 87),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u113 Z2506 113),Z7633,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3201⟩,⟨⟨(R u16 Z791 16),(R (R Z4813 u72 72) u87 87),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1825,(R Z5459 u96 96),Z1825,Z1825⟩,⟨(R u60 Z2645 60),(R (R Z7807 u64 64) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (R Z4855 u72 72) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u111 111),Z5645,(R (R u107 (R Z2237 u75 75) 107) u111 111),(R (R u107 (R Z2237 u75 75) 107) u111 111)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u16 Z367 16),Z4694,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R Z5127 u91 91) u96 96),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R Z6840 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R (R (R Z534 u12 12) u15 15) u43 43),(R (R (R (R Z4792 u20 20) u72 72) u84 84) u106 106),(R (R (R Z534 u12 12) u15 15) u43 43),(R (R (R Z534 u12 12) u15 15) u43 43)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5368 u20 20) u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7651 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4821 u72 72) u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5489 u106 106),Z1834,Z1834⟩,Z2734,Z3566⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3880,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1307,(R (R Z4887 u72 72) u106 106),Z1307,Z1307⟩,⟨Z2253,(R Z5743 u96 96),Z2253,Z2253⟩,Z2875⟩,⟨⟨(R u16 Z373 16),(R (R Z4754 u72 72) u87 87),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1502 29),(R Z5146 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6850,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R Z4800 u72 72),(R (R u76 (R Z614 u75 75) 76) u80 80),(R (R u76 (R Z614 u75 75) 76) u80 80)⟩,⟨(R Z1762 u106 106),(R (R Z5410 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),(R Z7687 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z1170 u31 31),(R (R Z4826 u72 72) u91 91),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1948,(R (R Z5527 u87 87) u91 91),Z1948,Z1948⟩,Z2762,Z3596⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R (R Z5081 u20 20) u84 84) u106 106),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u45 Z2303 45),Z5807,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2946⟩,⟨⟨Z459,(R Z4758 u72 72),Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z5186 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),(R Z6974 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z4808 u72 72),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨Z1819,(R Z5427 u87 87),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z7742 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3427⟩,⟨⟨Z1205,(R Z4836 u72 72),Z1205,Z1205⟩,⟨(R u103 (R u71 Z2022 71) 103),(R (R Z5587 u91 91) u96 96),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z2774,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1216,(R (R Z4850 u72 72) u96 96),Z1216,Z1216⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z5607 u96 96) u127 127),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,Z2786⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4402 u87 87),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u60 Z1417 60),(R (R Z5104 u87 87) u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),(R Z6821 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2979⟩,⟨⟨(R u76 Z497 76),(R (R (R (R Z4785 u20 20) u72 72) u84 84) u87 87),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5358 u20 20) u84 84) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z7634,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R u16 Z792 16),(R (R (R Z4814 u72 72) u87 87) u91 91),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1828,(R Z5460 u96 96),Z1828,Z1828⟩,(R (R Z2678 u84 84) u124 124),Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R Z4857 u72 72) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u111 111),(R (R Z5658 u91 91) u96 96),(R (R u107 (R Z2238 u75 75) 107) u111 111),(R (R u107 (R Z2238 u75 75) 107) u111 111)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u16 Z368 16),Z4696,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1477 29),(R Z5133 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6842,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u76 Z611 76),(R (R (R Z4794 u20 20) u72 72) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1723,(R (R Z5377 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z7681 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z1119,(R (R Z4822 u72 72) u87 87),Z1119,Z1119⟩,⟨Z1837,Z5499,Z1837,Z1837⟩,Z2748,Z3572⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3881,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1330,(R (R Z4897 u72 72) u127 127),Z1330,Z1330⟩,⟨(R u60 Z2254 60),(R Z5745 u96 96),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z2887 u104 104)⟩,⟨⟨(R u1 Z408 1),(R Z4755 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),(R (R Z5147 u96 96) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z6857 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R (R Z4801 u72 72) u91 91),(R (R u76 (R Z616 u75 75) 76) u80 80),(R (R u76 (R Z616 u75 75) 76) u80 80)⟩,⟨(R u107 (R u103 Z1796 103) 107),(R (R (R Z5411 u20 20) u84 84) u127 127),(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,⟨(R u113 Z2521 113),(R Z7731 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨(R (R Z1172 u7 7) u31 31),(R (R Z4827 u72 72) u96 96),(R (R Z1172 u7 7) u31 31),(R (R Z1172 u7 7) u31 31)⟩,⟨(R Z1971 u104 104),(R (R Z5537 u87 87) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2764,Z3614⟩⟩,⟨⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1375,(R (R Z5083 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u45 Z2305 45),(R Z5843 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u60 Z2958 60)⟩,⟨⟨Z478,(R (R Z4761 u72 72) u106 106),Z478,Z478⟩,⟨(R u29 Z1508 29),(R (R (R Z5313 u20 20) u84 84) u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z7237 u64 64),Z2435,Z2435⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z4809 u72 72),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩,⟨⟨Z1209,(R (R (R Z4838 u72 72) u91 91) u96 96),Z1209,Z1209⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5593 u91 91),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z2775,Z3758⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p8929 ok8929)
