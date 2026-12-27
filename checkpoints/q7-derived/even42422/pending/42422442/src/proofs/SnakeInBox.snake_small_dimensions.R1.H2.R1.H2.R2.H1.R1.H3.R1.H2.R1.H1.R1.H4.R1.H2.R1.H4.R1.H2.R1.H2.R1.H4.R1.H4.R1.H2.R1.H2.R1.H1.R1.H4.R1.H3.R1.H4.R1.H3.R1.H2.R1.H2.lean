import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s28280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 7896026214343152943150) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 7231754255613330292744) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8781587017975575740452) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174032212100) (lf 954870333050617872) (lf 79174032212100) (lf 79174032212100)) (node (lf 1482805) (lf 954868679756546112) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 8781532959386884407304) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547829) (lf 1044943972181000240) (lf 16443547829) (lf 16443547829))) (node (node (lf 936828446616682632) (lf 1135014321366990912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515701) (lf 1130494775330652172) (lf 1515701) (lf 1515701)) (node (lf 15101272277) (lf 7231952416195958210572) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443678910) (lf 8560262142076933308496) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6510092305) (lf 9297978747454954586128) (lf 6510092305) (lf 6510092305)) (node (lf 12953567420) (lf 138003205521456) (lf 12953567420) (lf 12953567420)) (node (lf 123709958062288) (lf 7305793440084505690132) (lf 123709958062288) (lf 123709958062288)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 846771849111306380) (lf 7896161322331974303790) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 6124985639985762959368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 1071947978161651750) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 954870334929666092) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 9371909865326282195008) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 8781623031379431981064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 1008922875703066708) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 1130531059349127182) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 891789700623810572) (lf 1728715) (lf 1728715)) (lf 3514795)) (node (node (lf 810742502000967812) (lf 7896125277042280857616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 891820486613844036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 7674584207470803320854) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 9298023803242437673012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879407054862) (lf 8560027915313891016712) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718383) (lf 7969885243834116915238) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387271) (lf 954862087988478004) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 9371900864724097204300) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 6051198665889813790732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306548920) (lf 9076861034940148318264) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14429642887) (lf 1144052852273938467) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 1130494776001740822) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 936826793187737614) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 8486322024707295297670) (lf 8264925065921484406828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1130533262130511942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933)) (lf 3539277))) (node (node (node (lf 4765048839) (lf 774698305241579536) (lf 4765048839) (lf 4765048839)) (node (lf 4362477615) (lf 7896071254737473241142) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734800) (lf 972852292208689160) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880275) (lf 882806686598234160) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 107215269199936) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076626847213796245654) (lf 1130484879457419272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 7231871351402665394188) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 9002983993249698086980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118757323341960) (lf 8264925050528321617936) (lf 118757323341960) (lf 118757323341960)) (node (lf 17114341567) (lf 137999849750566) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 9076536755975767752724) (lf 17114587351) (lf 17114587351)) (lf 3506477)) (node (node (lf 7046733833) (lf 963864884029227052) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 138003205849176) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 7674674287159932289060) (lf 16040927463) (lf 16040927463)) (lf 3473751)))) (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 864786790799114286) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8559919828922833928200) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 8560262117887677497380) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 1008895936393117712) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 1144019866924679232) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 7674737322161552801800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 114357799878704) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 112163272884296) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 1130517865075179532) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 7305793435686459179020) (lf 1007709) (lf 1007709)) (node (lf 70927023841377) (lf 9003056061838852423768) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 417827) (lf 7822284257551779889168) (lf 417827) (lf 417827)) (node (lf 565315) (lf 138005084799024) (lf 565315) (lf 565315)) (node (lf 942183) (lf 7674737328758622568468) (lf 942183) (lf 942183)) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 9371909855430677545006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 7305577260705321746440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 7231952430489609371686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 1008918473160097864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1044909888931430408) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 882806690624864312) (lf 16577896681) (lf 16577896681))) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 738671711003901972) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9076770938758344933388) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 8412526040113556504708) (lf 7896161305839299887120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 1130522266879852612) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 82471962411030) (lf 1990819) (lf 1990819)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 1144013269854912564) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 6789149491433807593480) (lf 5436448841) (lf 5436448841)) (node (lf 16040927441) (lf 8560226090190170095654) (lf 16040927441) (lf 16040927441))) (node (node (lf 783705509597364358) (lf 1135006073083625524) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 9371954907919625748556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 675616913140924428) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 1107986671993798712) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 7084324422609508073488) (lf 14429905047) (lf 14429905047)) (node (lf 16980091053) (lf 1130517865746268182) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 7969885230639977381902) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 7046750245) (lf 7084369473998944649260) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 108860242092102) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 828752495148138532) (lf 15369543845) (lf 15369543845)) (lf 3457359))) (node (node (node (lf 13355786375) (lf 810737552788455440) (lf 13355786375) (lf 13355786375)) (node (lf 3288702993) (lf 918834384642572342) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 7231952413996934955016) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 1044936275599491120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44533509398541) (lf 954868685058244672) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558581) (lf 1130504670667014152) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 8707610877302113878028) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054703804) (lf 7969930297422576746566) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 118759605043336) (lf 810727102596153360) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564847) (lf 1130512369261789222) (lf 1564847) (lf 1564847)) (node (lf 8657838175) (lf 7969741118750436147220) (lf 8657838175) (lf 8657838175)) (lf 3440943)) (node (node (lf 7046897673) (lf 9298077842039919706156) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 1130538761970434152) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 7305793448880598712356) (lf 16577847527) (lf 16577847527)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 8265006131814288850990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 630578723212591112) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 9076861023945032040484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 1134986279256612880) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 9298077853035035983936) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 8781541966586139164680) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086116386390070) (lf 118755846455344) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12013723795) (lf 123158389325896) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025017898) (lf 1130534357749841932) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12765696389844770111562) (lf 9076680866765797359628) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1729453183866994784) (lf 9076861061328427384936) (lf 1729453183866994784) (lf 1729453183866994784))) (node (node (lf 1466531) (lf 9371810759746200797200) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1130511270958104632) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 8781541973183208931348) (lf 1925349) (lf 1925349)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3211639) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 7084369478396991160372) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747527) (lf 9002677715489687502856) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 8560118003799113007142) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 878307492130979886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 1135023662652096584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1098953084459974664) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798329) (lf 9002902921859335503928) (lf 16577798329) (lf 16577798329))) (node (node (lf 1252047979033059334) (lf 1135024766928781398) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8389140541) (lf 1130512368053829652) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 9076861010750892507148) (lf 794717) (lf 794717)) (lf 3244303)) (node (node (lf 56628540203047) (lf 8265105194513416765456) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1130537660042870852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 828744803398647830) (lf 7047258181) (lf 7047258181)) (lf 3211591))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 8265105214304626065460) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436416017) (lf 7969741112153366380552) (lf 5436416017) (lf 5436416017)) (node (lf 130857723298000) (lf 9002983976757023670310) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 26939175854093) (lf 864791188510081078) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 9298167936022699835476) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 7231862344203410636812) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072827) (lf 8781541999571487998020) (lf 2072827) (lf 2072827))) (node (node (lf 12416376969) (lf 7895981161854204739600) (lf 12416376969) (lf 12416376969)) (node (lf 4362592303) (lf 1130538756467507222) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 9002686729286012026900) (lf 794719) (lf 794719)) (lf 3260711)) (node (node (lf 3825524745) (lf 864785691287486508) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453641) (lf 1130533262801600592) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 972867685371478052) (lf 7047274567) (lf 7047274567)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 864770297789153296) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8560117987306438590472) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 101163660148784) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5436219409) (lf 963875879145463872) (lf 5436219409) (lf 5436219409)) (node (lf 1405158271937331252) (lf 1130522262853320712) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549291054346960968) (lf 891789696731316236) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 70927023792239) (lf 8707836089169320017990) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 12751913102) (lf 8264952072126085890064) (lf 12751913102) (lf 12751913102)) (node (lf 4362543153) (lf 1130533259983028262) (lf 4362543153) (lf 4362543153)) (node (lf 8657838161) (lf 1107966880112836628) (lf 8657838161) (lf 8657838161)) (lf 3375413)) (node (node (lf 3154485291) (lf 9298122878036193493036) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 134149009530996) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 882795695508586532) (lf 16577781927) (lf 16577781927)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 954858784151896110) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 7305550239107557474312) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 891803990382477350) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167751181) (lf 783720904101576748) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025196665124454420) (lf 9298113881832055013440) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330671253) (lf 7969930263337716285448) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 130850474541104) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704687637) (lf 1008918473160097859) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 1130504671069667342) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 8560181039900245147660) (lf 2056413) (lf 2056413)) (lf 3318163)) (node (node (lf 99517413499013) (lf 1008885487811231760) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1130531062167699512) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9003056024455457079316) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3342711) (lf 4630814725) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 7527136372163099492404) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5033746447) (lf 7231862342004387381256) (lf 5033746447) (lf 5033746447)) (node (lf 17114718443) (lf 8560172046994641551398) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961448974183116652550) (lf 1135002774548742190) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508531) (lf 1144052852273938504) (lf 65424767508531) (lf 65424767508531)) (node (lf 103366625961301253300994070) (lf 7231763265011608305676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443449529) (lf 936849886153408568) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237127) (lf 1135030264486920288) (lf 1237127) (lf 1237127)) (node (lf 499757) (lf 1130531059751780372) (lf 499757) (lf 499757)) (node (lf 8389369933) (lf 747675606690611214) (lf 8389369933) (lf 8389369933)) (lf 3326229)) (node (node (lf 819750800901554310) (lf 9371954874934276915216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 972886379418288198) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 6789149506826970382372) (lf 7852564517) (lf 7852564517)) (lf 3375437))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 9372080995515052818484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632368042000) (lf 828737101985349640) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1990771) (lf 9076861025044543668262) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898505) (lf 1008913531129298998) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 9371954913417183887446) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 8707601870102859120652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 936856483223175236) (lf 2072701) (lf 2072701))) (node (node (lf 14563844233) (lf 7084333429808762830864) (lf 14563844233) (lf 14563844233)) (node (lf 8523341871) (lf 137999715532836) (lf 8523341871) (lf 8523341871)) (node (lf 1040479) (lf 7305649324896429572116) (lf 1040479) (lf 1040479)) (lf 3375405)) (node (node (lf 3288637449) (lf 8265006130714777223212) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 138002668978256) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1098968476816900132) (lf 7449927719) (lf 7449927719)) (lf 3539285))) (node (node (node (lf 4899086345) (lf 107212047974416) (lf 4899086345) (lf 4899086345)) (node (lf 12282388627) (lf 9298167919530025418806) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610195) (lf 7674728314962298044424) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549861) (lf 1044942872669356080) (lf 16980549861) (lf 16980549861))) (node (node (lf 114908697059465) (lf 1008911876090257472) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526455) (lf 1130537656016338952) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 1062926485121531916) (lf 15101272279) (lf 15101272279)) (node (lf 115457138711704186634616894) (lf 9076861042636729712710) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122058542596238) (lf 7527091316375616405520) (lf 122058542596238) (lf 122058542596238)) (node (lf 96718788228421268288241712) (lf 138001863180336) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1013431976714764496) (lf 8560117993903508357140) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506485)) (node (node (lf 11611234443) (lf 9372080991117006307372) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 5460866824533992112136) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908967) (lf 8707755005684329529380) (lf 1908967) (lf 1908967)) (lf 3539291))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 8264961095818015064110) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 7305541231908302716936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 9002947946860493013028) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 963859940119330832) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 963875879145504832) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 9002893888271801679880) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 108860241657904) (lf 16443416757) (lf 16443416757))) (node (node (lf 114358941237388) (lf 1144019869408149568) (lf 114358941237388) (lf 114358941237388)) (node (lf 1581241) (lf 137998104920076) (lf 1581241) (lf 1581241)) (node (lf 1777877) (lf 7305739392490930634764) (lf 1777877) (lf 1777877)) (node (lf 1148555360443547838) (lf 972891877311971408) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 303139) (lf 9371765723749927010320) (lf 303139) (lf 303139)) (node (lf 12953567416) (lf 138004279394352) (lf 12953567416) (lf 12953567416)) (node (lf 123709823844560) (lf 7674728321559367811092) (lf 123709823844560) (lf 123709823844560)) (lf 3473719))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674276) (lf 8265096203806836424750) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 666607514862911496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 1098969576328527910) (lf 16980484301) (lf 16980484301))) (node (node (lf 95117487743109) (lf 963877534184423468) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 9298167925027583557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 9002983960264349253640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7969876246530466807864) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1008922871206674499) (lf 14295408773) (lf 14295408773)) (node (lf 2056371) (lf 1130533258372415502) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 7969930265536739541004) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 1026919682631049378) (lf 8265060158517142978576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 1130512371275055172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 747680004737122326) (lf 1925315) (lf 1925315)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 9371810779537410097204) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879407022094) (lf 9002749773083725561864) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1144045712696983726) (lf 8560181054193896308774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745239183) (lf 1008905283517022260) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258007) (lf 8265105227498765598796) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 666609713886167052) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019664322756792) (lf 1062950675720011832) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14429905047) (lf 1144052854756982908) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 137998776008726) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 972855590743572494) (lf 16980386013) (lf 16980386013)) (lf 3391773)) (node (node (lf 3288653861) (lf 9297942734051098345516) (lf 3288653861) (lf 3288653861)) (node (lf 1035945575395639430) (lf 1130534361642156102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 8781397866791225835556) (lf 15906676901) (lf 15906676901)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 878296495001272336) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 8265006136212335362102) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1044909887320358920) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 891813885987192880) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 918839888039215168) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 1130485978969063432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 7305658327697637818380) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852565098911132447113276) (lf 972885280242204740) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118759605059732) (lf 9297942718657935556624) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819292335) (lf 1130504672680280102) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 747678905225494548) (lf 1827031) (lf 1827031)) (lf 3522861)) (node (node (lf 3825606665) (lf 1008900880974020652) (lf 3825606665) (lf 3825606665)) (node (lf 57729259970569) (lf 1130533264412213352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 7969822192339821985828) (lf 16577798375) (lf 16577798375)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 7527136368864564609070) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 8707493781512778776584) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 8781623046772594769956) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476787339) (lf 1008885487811190800) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 7822338327135587500096) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 7969885227341442498568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826975260759) (lf 1044953867785797680) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 117658683621448) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 1130522263121756172) (lf 516139) (lf 516139)) (node (lf 778323) (lf 7674728317161321299980) (lf 778323) (lf 778323)) (node (lf 70927023841345) (lf 1044953869396541528) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1351843) (lf 7896071233846752313360) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 138005219033136) (lf 581699) (lf 581699)) (node (lf 942187) (lf 7969885233938512265236) (lf 942187) (lf 942187)) (lf 3277113))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 9298167915131978907694) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436432455) (lf 7674512142180183867400) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590573) (lf 7305739406784581795878) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 1144008874291871788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 1144026463994478664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 9076861008551869251592) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896665) (lf 7674737348549831868472) (lf 16577896665) (lf 16577896665))) (node (node (lf 1252030384766599174) (lf 1008923975214694486) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4362575925) (lf 137998641790996) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 8707908114877520871436) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 1368103) (lf 8265096187314162008080) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1130531062973005892) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8929278100447367282850) (lf 7231952421693516349462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 8265060178308352278580) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 7231871349203642138632) (lf 6510223437) (lf 6510223437)) (node (lf 15906709713) (lf 936839990548758566) (lf 15906709713) (lf 15906709713))) (node (node (lf 1187857) (lf 1144013272338382900) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 8265105231896812109908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 6789077436038792790028) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 7674737355146901635140) (lf 1024123) (lf 1024123))) (node (node (lf 10134659209) (lf 774698305577123856) (lf 10134659209) (lf 10134659209)) (node (lf 1135012671898681516) (lf 1130522263792844822) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1135030266232471756) (lf 8560262105793049591822) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522845)) (node (node (lf 3825606695) (lf 819749695013699628) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 138001997889606) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 882795691481890852) (lf 1892455) (lf 1892455)) (lf 3539279))) (node (node (node (lf 10134610055) (lf 819744752043212816) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605713) (lf 954863182198407222) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 7305739390291907379208) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 1062950674377408560) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3288473609) (lf 954868679756505152) (lf 3288473609) (lf 3288473609)) (node (lf 3825655861) (lf 1130511267736879112) (lf 3825655861) (lf 3825655861)) (node (lf 1549291054346977364) (lf 747674512547692556) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1139548161054572732) (lf 8560226107782356140102) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 172045) (lf 7527082309176361648144) (lf 172045) (lf 172045)) (node (lf 17114325167) (lf 1130517866820010022) (lf 17114325167) (lf 17114325167)) (node (lf 8657838173) (lf 8560036929110215540756) (lf 8657838173) (lf 8657838173)) (lf 3457327)) (node (node (lf 10920940896786848202788) (lf 7896161321232462676012) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57730333745161) (lf 138004279591016) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 7674728330355460833316) (lf 16040911047) (lf 16040911047)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 9298023799943902789678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 6124958618387998687240) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484331) (lf 1098968477622763556) (lf 16980484331) (lf 16980484331))) (node (node (lf 3020038157) (lf 1135014318145765392) (lf 3020038157) (lf 3020038157)) (node (lf 93089501971846011145191444) (lf 9371864829330008408128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 9002902895471056437256) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 127551939608624) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161207443) (lf 138551552344136) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1130485979371716622) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 882782501369053196) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 9076870070726705397868) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 918813493921644560) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1130512370469748792) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9002902902068126203924) (lf 1990885) (lf 1990885)) (lf 3473723))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 819754093060210740) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436399631) (lf 6125057697579801018376) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 828753599491670054) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828891648401540) (lf 1008901980485435427) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424645268) (lf 1008923970718318664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 6051171644292049518604) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577667257) (lf 9076689898154307928120) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237139) (lf 1144031966183538774) (lf 1237139) (lf 1237139)) (node (lf 4094074925) (lf 936830094608564244) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 738668407435853838) (lf 6241820749) (lf 6241820749)) (lf 3522833)) (node (node (lf 88859811120685952352403462) (lf 9298122862643030704144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1130538759554515012) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8560262110191096102934) (lf 7852630117) (lf 7852630117)) (lf 3227975))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 9298122882434240004148) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223377) (lf 8560036922513145774088) (lf 6510223377) (lf 6510223377)) (node (lf 15973843152) (lf 972868787567788070) (lf 15973843152) (lf 15973843152))) (node (node (lf 44531361898509) (lf 878307492667850806) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107859607) (lf 9371954912317672259668) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 7305649320498383061004) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 891820486949388356) (lf 2089211) (lf 2089211))) (node (node (lf 14563860617) (lf 8264916043329066860560) (lf 14563860617) (lf 14563860617)) (node (lf 8523358271) (lf 137998776664086) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 6125057704176870785044) (lf 8523620447) (lf 8523620447)) (lf 3326247)) (node (node (lf 7046897703) (lf 7527136367765052981292) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745223) (lf 1130534362313244752) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1044925280483147812) (lf 7047274535) (lf 7047274535)) (lf 3424597))) (node (node (node (lf 13355901063) (lf 878307490117713936) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 9298077847537477845046) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 9002839845076273135624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 891820483057057840) (lf 16980549875) (lf 16980549875))) (node (node (lf 82209907429028706310520840) (lf 963877535526600768) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12416639157) (lf 1130531058946473992) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 936825693676109836) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975227999) (lf 8781623065464292442182) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14899396750) (lf 9371756716550672252944) (lf 14899396750) (lf 14899396750)) (node (lf 70922862534705) (lf 1130534359494672422) (lf 70922862534705) (lf 70922862534705)) (node (lf 106390194929471084095537232) (lf 81372450783252) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391797)) (node (node (lf 7181033515) (lf 9371909854331165917228) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 138005084897396) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 7674737337554715590692) (lf 15503777959) (lf 15503777959)) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 1008901980485648430) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 7674485120582419595272) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 936839987327270950) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 864785697394393132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593222676) (lf 9371900858127027437632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 936823497874341896) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 134149009473584) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645083369476) (lf 1008918479804039244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 1130511268139532302) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 8707754992490189996044) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 125906229502117) (lf 1134986279256653840) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 1130533261190987832) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 9076861015148939018260) (lf 1990887) (lf 1990887)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 7822284277342989189172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449665551) (lf 7305649318299359805448) (lf 7449665551) (lf 7449665551)) (node (lf 16040943791) (lf 8781532975879558823974) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 819754099167117364) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 7896161338824648720460) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 7674485122781442850828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15638143161) (lf 8560262128882793775160) (lf 15638143161) (lf 15638143161))) (node (node (lf 1499287) (lf 1144037461594194016) (lf 1499287) (lf 1499287)) (node (lf 8389107757) (lf 1130537656821645332) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 7305658328797149446158) (lf 761933) (lf 761933)) (lf 3162391)) (node (node (lf 1035927981531652258) (lf 9372080975723843518480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200121538) (lf 1130522267014070342) (lf 126458200121538) (lf 126458200121538)) (node (lf 6778560549) (lf 7305658340891777351716) (lf 6778560549) (lf 6778560549)) (lf 3391821))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 864791188845625398) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 882780298319101960) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 1062940780115361830) (lf 7986913395) (lf 7986913395))) (node (node (lf 3288473615) (lf 1135007172595253302) (lf 3288473615) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 9372081014206750490710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 9002749775282748817420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 70926889558125) (lf 8560262135479863541828) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14564139157) (lf 783705504831881232) (lf 14564139157) (lf 14564139157)) (node (lf 12953575607) (lf 891802894427799588) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 7674584206371291693076) (lf 15101321431) (lf 15101321431)) (lf 3391789)) (node (node (lf 7046832165) (lf 9298023798844391161900) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 1130531064315183192) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1107975676205858852) (lf 7986798663) (lf 7986798663)) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 918813493921603600) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308953267) (lf 9371954895824997842998) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 7969876220142187741192) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549845) (lf 107760730013744) (lf 16980549845) (lf 16980549845))) (node (node (lf 114908697043081) (lf 1008913531800387648) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515703) (lf 1130538755527983112) (lf 1515703) (lf 1515703)) (node (lf 15101272279) (lf 1098955282677366796) (lf 15101272279) (lf 15101272279)) (node (lf 115457138711704186097745982) (lf 1062958372301406278) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 532497) (lf 7822239221555506102288) (lf 532497) (lf 532497)) (node (lf 106115624304824) (lf 108859906113584) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 9002839851673342902292) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522869)) (node (node (lf 15772000427) (lf 7084360467899201519662) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 6051162634893771505672) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908965) (lf 891802894763343908) (lf 1908965) (lf 1908965)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 9297978763947629002798) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 7674476113383164837896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 9076734923155465437220) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 963849490866397200) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 1008911876090298432) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 9076680864566774104072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 972891874627551280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114358941237384) (lf 1144019866924638272) (lf 114358941237384) (lf 114358941237384)) (node (lf 499763) (lf 1130511268005314572) (lf 499763) (lf 499763)) (node (lf 1843417) (lf 8560117989505461846028) (lf 1843417) (lf 1843417)) (node (lf 1148555359906676926) (lf 9076861048134287851600) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 319523) (lf 864770298124697616) (lf 319523) (lf 319523)) (node (lf 12953551032) (lf 138004547862576) (lf 12953551032) (lf 12953551032)) (node (lf 942181) (lf 7969876226739257507860) (lf 942181) (lf 942181)) (lf 3506487))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 8265105211006091182126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 6789068426640514777096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 1107976775717486630) (lf 16980484269) (lf 16980484269))) (node (node (lf 112709673787525) (lf 1008900885470511148) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 9371954901322555981888) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 9076770936559321677832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 8560172056890246201400) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670933) (lf 1008922877850550356) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 1130534357884059662) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 8560262104693537964044) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 1026915284114751620) (lf 9298077826646756917264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1130517868833275972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 828744798566744086) (lf 1925283) (lf 1925283)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 963869282075738164) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879004368910) (lf 738665114269679624) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040960233) (lf 891803994274971686) (lf 16040960233) (lf 16040960233))) (node (node (lf 11745222795) (lf 1008905279020490804) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 9371909871923351961676) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 6789068428839538032652) (lf 122610110881991) (lf 122610110881991)) (node (lf 135255501242552) (lf 1071957874974769208) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12282159239) (lf 1144052856904466556) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 1130504671606538262) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 78073915899918) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 3825524773) (lf 7084360466799689891884) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 1130537660177088582) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 9002758795676143108132) (lf 16443547845) (lf 16443547845)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622097) (lf 9298023804341949300790) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 1098953083654111240) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 936849882931986480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288473613) (lf 918839882200670272) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1130494775062216712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 7969741114352389636108) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664395965) (lf 1044942874280263748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972878684649324680) (lf 9371729694952907980816) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564855) (lf 1130511269750145062) (lf 1564855) (lf 1564855)) (node (lf 2089183) (lf 6789149498030877360148) (lf 2089183) (lf 2089183)) (lf 3359023)) (node (node (lf 7046897713) (lf 1144008871808401452) (lf 7046897713) (lf 7046897713)) (node (lf 57730333810761) (lf 1130534363923857512) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 7822284274044454305838) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 9002641686692668473352) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 972867688056160292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 7896125303430559924288) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 8560181037701221892104) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 1062968266563715120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 117660831105096) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 1130531059214909452) (lf 417835) (lf 417835)) (node (lf 680011) (lf 7969876222341210996748) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 9076861052532334362712) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1368227) (lf 8265006115321614434320) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 8590942256) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8560181044298291658772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 7449747531) (lf 7969660047360073564168) (lf 7449747531) (lf 7449747531)) (node (lf 139104127393965) (lf 7674674288259443916838) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 864786796906020910) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 963886874261880904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1062924287440945160) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896633) (lf 7969885253729721565240) (lf 16577896633) (lf 16577896633))) (node (node (lf 1252047976952643590) (lf 1008923970718318659) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362575917) (lf 1130504671472320532) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 9003056020057410568204) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 3691372583) (lf 9298113855443775946768) (lf 3691372583) (lf 3691372583)) (node (lf 1026932878448541828) (lf 1130533261996294212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 7305739397988488773654) (lf 7315726437) (lf 7315726437)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 7896161325630509187124) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 7305658325498614562824) (lf 5436448785) (lf 5436448785)) (node (lf 130857723298000) (lf 8560262118987189125158) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9346855575561) (lf 1144021519816441908) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 9298122900026426048596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 6125057699778824273932) (lf 135804116164759) (lf 135804116164759)) (node (lf 1040507) (lf 7969885260326791331908) (lf 1040507) (lf 1040507))) (node (node (lf 12416376981) (lf 7527046280379342618640) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 1130531059885998102) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9076861011850404134926) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 3288653833) (lf 8264961094718503436332) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852103) (lf 1130522267685158992) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 891802890870849572) (lf 7449944167) (lf 7449944167)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 819734301515366416) (lf 11208351879) (lf 11208351879)) (node (lf 4362477585) (lf 1008906378532159542) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 7674674271766769500168) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 1098979471933243440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435957257) (lf 954870336271843392) (lf 5435957257) (lf 5435957257)) (node (lf 4362543159) (lf 1130512367248523272) (lf 4362543159) (lf 4362543159)) (node (lf 1549287205854937160) (lf 828739301008605196) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1139548160517701820) (lf 936857582734803014) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1279072875734794252) (lf 7822230214356251344912) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 2089151) (lf 1130522264866586662) (lf 2089151) (lf 2089151)) (node (lf 6510288977) (lf 9002758786880050085908) (lf 6510288977) (lf 6510288977)) (lf 3506479)) (node (node (lf 10920940896786848202760) (lf 8265096202707324796972) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1663051) (lf 1130534364192292972) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7969876235535350530084) (lf 16040911015) (lf 16040911015)) (lf 3342681)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 9371810776238875213870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 639585917098639368) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 828753594659766310) (lf 15906726093) (lf 15906726093))) (node (node (lf 5167521805) (lf 1144003925214478352) (lf 5167521805) (lf 5167521805)) (node (lf 93091568025198314593337380) (lf 7896161332227578953792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 9076689871766028861448) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783987) (lf 1108015258624950320) (lf 17114783987) (lf 17114783987))) (node (node (lf 945853788350218387) (lf 139651063988296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548467) (lf 1130494775464869902) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 7674737324360576057356) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 9076897092324469669996) (lf 3260675) (lf 3260675))) (node (node (lf 3557138469) (lf 954842291477479440) (lf 3557138469) (lf 3557138469)) (node (lf 1663171) (lf 1130517868027969592) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 891794098670321684) (lf 1876163) (lf 1876163)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810447) (lf 8264961099116549947444) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747471) (lf 738665108900970504) (lf 7449747471) (lf 7449747471)) (node (lf 8523735143) (lf 7305793449980110340134) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1135030259721961544) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 6124958620587021942796) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580633) (lf 891813889879621688) (lf 16443580633) (lf 16443580633))) (node (node (lf 12282159251) (lf 1135030262339436640) (lf 12282159251) (lf 12282159251)) (node (lf 499765) (lf 1130517865612050452) (lf 499765) (lf 499765)) (node (lf 8389369941) (lf 7674584203072756809742) (lf 8389369941) (lf 8389369941)) (lf 3195157)) (node (node (lf 100617059360903) (lf 9371909838938003128336) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 138001863671876) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 9076861016248450646038) (lf 7315693637) (lf 7315693637)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 9298167918430513791028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 9002758780282980319240) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973810384) (lf 8781695105466144456742) (lf 15973810384) (lf 15973810384))) (node (node (lf 1140973577) (lf 1008906383028650038) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669479) (lf 9372081013107238862932) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 7674584201973245181964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 7969930296323065118788) (lf 2056435) (lf 2056435))) (node (node (lf 14564139159) (lf 9297933711458680799248) (lf 14564139159) (lf 14564139159)) (node (lf 4228309039) (lf 747687706351681572) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 738671705970737172) (lf 778327) (lf 778327)) (lf 3424553)) (node (node (lf 7046750217) (lf 7822284272944942678060) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964745) (lf 1130537660848177232) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 1062939679261065252) (lf 7986864231) (lf 7986864231)) (lf 3473749))) (node (node (node (lf 13356032135) (lf 89619861930000) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 8265096208204882935862) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 828737106817253384) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 936856480001851440) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 1008911876090232867) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 1130533257969762312) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 972854491231944716) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227967) (lf 972886379753832518) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14899724438) (lf 7084369458605781860368) (lf 14899724438) (lf 14899724438)) (node (lf 8657575993) (lf 137999850405926) (lf 8657575993) (lf 8657575993)) (node (lf 123710025179345) (lf 7231952420594004721684) (lf 123710025179345) (lf 123710025179345)) (lf 3424565)) (node (node (lf 90068884478223274941366282) (lf 9298167914032467279916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 138005219115126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 7969885242734605287460) (lf 1908841) (lf 1908841)) (lf 3473755)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 8265060175009817395246) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 7969633025762309292040) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 972868784883105830) (lf 16980484325) (lf 16980484325))) (node (node (lf 95117487743115) (lf 878307491996762156) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 8265105220901695832128) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 8560262102494514708488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 135248521117744) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 1144026468625399884) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 1130512367651176462) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 9002902897670079692812) (lf 1827019) (lf 1827019)) (lf 3449251)) (node (node (lf 125905692565637) (lf 1143993478645612560) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 1130537659237564472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 9076897043945958047764) (lf 1892547) (lf 1892547)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 91277957880799342247591950) (lf 7896071253637961613364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879407054918) (lf 7674584199774221926408) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718439) (lf 882796795020214310) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 864790095440904244) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508519) (lf 8265096220299510841420) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 7969633027961332547596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135256306680024) (lf 8781623057767711047736) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1761431) (lf 1144037459110920259) (lf 1761431) (lf 1761431)) (node (lf 1024061) (lf 81372451397652) (lf 1024061) (lf 1024061)) (node (lf 1024093) (lf 7969741115451901263886) (lf 1024093) (lf 1024093)) (lf 3277079)) (node (node (lf 1035923583015338118) (lf 7084333445201925619756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117661100425350) (lf 1044943973456347206) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638241477) (lf 7674593222366639472676) (lf 15638241477) (lf 15638241477)) (lf 3457357))) (node (node (node (lf 2617434119) (lf 3211649) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 7527136373262611120182) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 891787497708060680) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 1071947979370119206) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 105564055601216) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925158) (lf 9372081019704308629600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 738667313292935180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 8707836088069808390212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14564139145) (lf 7527055287578597376016) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 90168544419876) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 7969732111551181389844) (lf 17114603743) (lf 17114603743)) (lf 3440941)) (node (node (lf 3825508361) (lf 9371810775139363586092) (lf 3825508361) (lf 3825508361)) (node (lf 44535120437257) (lf 1130537661385048152) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 90168543805476) (lf 7986798631) (lf 7986798631)) (lf 3408215))) (node (node (node (lf 9731907719) (lf 918841536031588368) (lf 9731907719) (lf 9731907719)) (node (lf 16308920467) (lf 9372080996614564446262) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 8560172030501967134728) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549813) (lf 936857579513495600) (lf 16980549813) (lf 16980549813))) (node (node (lf 79724123619464) (lf 1135012670153392192) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 137997837139976) (lf 12953526453) (lf 12953526453)) (node (lf 1777879) (lf 1107962482066325516) (lf 1777879) (lf 1777879)) (node (lf 115457101795695841518534718) (lf 1071965571556163654) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 794641) (lf 7896026197850478526480) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 138001997414448) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 9076626827968315326484) (lf 123709958095064) (lf 123709958095064)) (lf 3359031)) (node (node (lf 11745452171) (lf 8264952088618760306734) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 6124949611188743929864) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 7969930278730879074340) (lf 7449976939) (lf 7449976939)) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 9371765740242601426990) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 7969624018563054534664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 936838891037130788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 1135012667535720512) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 882780302345797640) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1044949469739221040) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114358941221000) (lf 1144021520621748288) (lf 114358941221000) (lf 114358941221000)) (node (lf 499755) (lf 1130512367516958732) (lf 499755) (lf 499755)) (node (lf 761939) (lf 828739305840508940) (lf 761939) (lf 761939)) (node (lf 9408965512754617893054) (lf 8707908156658962727000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 138004682096688) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 9002893894868871446548) (lf 876647) (lf 876647)) (lf 3522871))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 9298122879135705120814) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 7231790284410349322248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 91268055433254) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 1008900880973979692) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 9372081002112122585152) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 972852294893371400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372058511608756486326) (lf 9002893914660080746552) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954862087049461892) (lf 1135023667417153620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004373065187498) (lf 1130538755930636302) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1126021967398977738) (lf 8707836057283482812428) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3211529)) (node (node (lf 1026919682161262724) (lf 9371864802941729341456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 972885279906660420) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 1107967979624464406) (lf 1990851) (lf 1990851)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 1008905279020531764) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 747672308155727880) (lf 1712209) (lf 1712209)) (node (lf 16040960209) (lf 7969930279830390702118) (lf 16040960209) (lf 16040960209))) (node (node (lf 11745222791) (lf 1008913530995081268) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 9298167931624653324364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 8559955859918876213260) (lf 135804250415303) (lf 135804250415303)) (node (lf 134155989614776) (lf 1098979472739041336) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14429642887) (lf 6420241635954756255760) (lf 14429642887) (lf 14429642887)) (node (lf 16980091061) (lf 1130511268676403222) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 828740405352136718) (lf 16980353237) (lf 16980353237)) (lf 3473693)) (node (node (lf 2617548809) (lf 8264952087519248678956) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 1130538759688732742) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 747687706687225892) (lf 16443547813) (lf 16443547813)) (lf 3440975))) (node (node (node (lf 11208302727) (lf 783705504496336912) (lf 11208302727) (lf 11208302727)) (node (lf 4362477613) (lf 9371810780636921724982) (lf 4362477613) (lf 4362477613)) (node (lf 7718232147) (lf 74775381016584) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 972878680487821360) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 918841539252813888) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 137997836484616) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 8560036924712169029644) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054703836) (lf 9076861041537218084932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 118759605059720) (lf 7084360451406527102992) (lf 118759605059720) (lf 118759605059720)) (node (lf 17114325175) (lf 891803993939427366) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 7305658332095684329492) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 7046832137) (lf 8265060173910305767468) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852041) (lf 1130537662458789992) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 828752499980042276) (lf 15638257831) (lf 15638257831)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 7896071250339426730030) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 9076428662987640897544) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590572) (lf 1044925282094219300) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 909820592747806859) (lf 1134996725959720976) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864341) (lf 8265060184905422045248) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 8707754990291166740488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798732086116386390102) (lf 1071975465952673840) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 123156241842248) (lf 14161191059) (lf 14161191059)) (node (lf 1007659) (lf 1130533258238197772) (lf 1007659) (lf 1007659)) (node (lf 1007699) (lf 8560172032700990390284) (lf 1007699) (lf 1007699)) (node (lf 70926889394241) (lf 1108004264179843160) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1400995) (lf 9298023783451228373008) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 16845373488) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 8707754996888236507156) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 9372080992216517935150) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436432399) (lf 8559955857719852957704) (lf 5436432399) (lf 5436432399)) (node (lf 9298226494919463764140) (lf 7969822193439333613606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401546) (lf 864786790463569966) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002839869819446395028) (lf 1008922871206674504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1071931486695702536) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577798361) (lf 8560181064089500958776) (lf 16577798361) (lf 16577798361))) (node (node (lf 10256777044238822162438) (lf 1008923977362178134) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532541) (lf 1130511268542185492) (lf 532541) (lf 532541)) (node (lf 8389402717) (lf 1044912087954685964) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 3154436103) (lf 9371900831738748370960) (lf 3154436103) (lf 3154436103)) (node (lf 1026937276495052932) (lf 1130534361507938372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 7674674279463350894614) (lf 7852597349) (lf 7852597349)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 8265096207105371308084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223433) (lf 7674593206973476683784) (lf 6510223433) (lf 6510223433)) (node (lf 15973843176) (lf 8781623047872106397734) (lf 15973843176) (lf 15973843176))) (node (node (lf 1140973581) (lf 864791194952532022) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 9371909876321398472788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 738667307924226060) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007731) (lf 8560181070686570725444) (lf 1007731) (lf 1007731))) (node (node (lf 14563860629) (lf 7822194185559232315408) (lf 14563860629) (lf 14563860629)) (node (lf 4362592311) (lf 1130537656955863062) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 675621311187435540) (lf 6510338135) (lf 6510338135)) (lf 3162407)) (node (node (lf 7046832167) (lf 9297978762848117375020) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 1130531063778312272) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 936838887815643172) (lf 7986815079) (lf 7986815079)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1135007169977581622) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 7969822176946659196936) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798484) (lf 1107986671322202160) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44533509398537) (lf 963875884313002048) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543157) (lf 1130517864806744072) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054346977352) (lf 882782497342357516) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9335178535360133824700) (lf 8560262136579375169606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819030159) (lf 7896017190651223769104) (lf 12819030159) (lf 12819030159)) (node (lf 1581121) (lf 1130531060959739942) (lf 1581121) (lf 1581121)) (node (lf 8657838169) (lf 828743699055116308) (lf 8657838169) (lf 8657838169)) (lf 3522863)) (node (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 1130538762238869612) (lf 630859) (lf 630859)) (node (lf 16577781959) (lf 8560172045895129923620) (lf 16577781959) (lf 16577781959)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 918829986596061230) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 7231763262812585050120) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726061) (lf 882796790993518630) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217707533) (lf 1143993478645571600) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 8265096213702441074752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 891787501600555016) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 129750962896944) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 1008918477656555596) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 137998239137806) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7969885229540465754124) (lf 1810635) (lf 1810635)) (node (lf 3285391) (lf 1108015259296120940) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044026257412) (lf 963849490866438160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1130522266074546232) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 8560262109091584475156) (lf 1876131) (lf 1876131)) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 864790089333997620) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 6789140484234552836104) (lf 7449698375) (lf 7449698375)) (node (lf 8523735087) (lf 7969876236634862157862) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 1008901980485607470) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 1144037459110920264) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 639588116121894924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443580601) (lf 7969930289725995352120) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642899) (lf 1135030259721961539) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 1130522263658627092) (lf 8389107765) (lf 8389107765)) (node (lf 761941) (lf 7969732108252646506510) (lf 761941) (lf 761941)) (lf 3277077)) (node (node (lf 127005875364007) (lf 9298167898639304491024) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1130517868967493702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 747687701318516772) (lf 7852564549) (lf 7852564549)) (lf 3293511))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 9371954894725486215220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 747672313524437000) (lf 44535388905489) (lf 44535388905489)) (node (lf 15839592656) (lf 1044926381605847078) (lf 15839592656) (lf 15839592656))) (node (node (lf 26939175854089) (lf 1008906378532118582) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418967) (lf 9298167937122211463254) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 8560027917512914272268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 8560226106682844512324) (lf 2056427) (lf 2056427))) (node (node (lf 12416360585) (lf 9371720687753653223440) (lf 12416360585) (lf 12416360585)) (node (lf 8523341879) (lf 90168208261156) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 6789140490831622602772) (lf 8523604055) (lf 8523604055)) (lf 3244331)) (node (node (lf 3825606693) (lf 7896071249239915102252) (lf 3825606693) (lf 3825606693)) (node (lf 57729259986953) (lf 1130538760359821392) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1071946878650023972) (lf 7449927751) (lf 7449927751)) (lf 3490133))) (node (node (node (lf 1122313) (lf 79169669586960) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 8265105215404137693238) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 7305793433487435923464) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662517) (lf 972885277557686320) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697059469) (lf 1008911880586788928) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526455) (lf 1130534357481406472) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 1044912086343614476) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747998) (lf 1044943973791891526) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14899724430) (lf 819734301850910736) (lf 14899724430) (lf 14899724430)) (node (lf 8657575985) (lf 138001057775664) (lf 8657575985) (lf 8657575985)) (node (lf 123709890961617) (lf 7305739396888977145876) (lf 123709890961617) (lf 123709890961617)) (lf 3473717)) (node (node (lf 11745468587) (lf 9371954890327439704108) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 5239505895649074839560) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 8560181053094384680996) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 9371864819434403758126) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 6051198663690790535176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1044926379994775590) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787531) (lf 918841537910636588) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573477) (lf 9298122889031309770816) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 8707836055084459556872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783927) (lf 7305793459875714990136) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408787) (lf 963886881576763476) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 1130517865209397262) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 9076689873965052117004) (lf 2056415) (lf 2056415)) (lf 3482023)) (node (node (lf 125906229436549) (lf 7822338300747308433424) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 138001058365496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 738672805482364950) (lf 1892515) (lf 1892515)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 8265006135112823734324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423588385046542) (lf 7969732104954111623176) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040911023) (lf 7674737338654227218470) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 878307492533633076) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508503) (lf 9298113888429124780108) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 8559928838321111941132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135256306679992) (lf 972878683172438072) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12282159239) (lf 1144037463741677664) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 137998642446356) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 747675612059320334) (lf 15101305045) (lf 15101305045)) (lf 3326231)) (node (node (lf 1035927981061849222) (lf 7822203208151649861676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126457193447558) (lf 1130531063107223622) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241445) (lf 7969741127546529169444) (lf 15638241445) (lf 15638241445)) (lf 3490125))) (node (node (node (lf 4764917767) (lf 774708755769425936) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365777) (lf 7822284278442500816950) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206673) (lf 936823494652854280) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 1098969577134391334) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 105557948653632) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 1130481580922486792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 747674507178983436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 8781623064364780814404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165137297544) (lf 7822203192758487072784) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581247) (lf 137999716188196) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 8560027921910960783380) (lf 1843423) (lf 1843423)) (lf 3457325)) (node (node (lf 7046897701) (lf 918828887084433452) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745221) (lf 118755846742104) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 7305739405685070168100) (lf 6912794663) (lf 6912794663)) (lf 3424599))) (node (node (node (lf 9731907717) (lf 954842291477438480) (lf 9731907717) (lf 9731907717)) (node (lf 8929043885775664726162) (lf 918839882200711232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 8707745983091911983112) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 972886377069330480) (lf 16443547861) (lf 16443547861))) (node (node (lf 936828446616682632) (lf 1135012667535679552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 1130481581190922252) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 76974404272140) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443678942) (lf 1098987169320435782) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 794689) (lf 8264961079325340647440) (lf 794689) (lf 794689)) (node (lf 106115624304824) (lf 138002668585008) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095056) (lf 828743703887020052) (lf 123709958095056) (lf 123709958095056)) (lf 3408183)) (node (node (lf 15772016811) (lf 7084369475098456277038) (lf 15772016811) (lf 15772016811)) (node (lf 59929625468997) (lf 630578717843881992) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 8560226089090658467876) (lf 7315742763) (lf 7315742763)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p28280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f46f98ff300a201c40368da11a6a03546f98dfd095e30f470387ed00063f442b7873f201a13ba3f6c4af00f61cac3cc87ed20053fce6f08ff300e2403e0e88dbc9fe737841c580511b421abc35a8e051c06176c25a82bf0782196c7fe4cd586be05c2253cff3187a129c0658081007633540728dce894f37fc3a684a6a01306347aa490d8d4a0b82253cff3187a37fc6f9890d0d761ac435b8dfd1c0a380c256865b094e05446d044a78bb60e2c02f83c10f6e1fec41b8693056a0b146de818d1055128e2518515094d24366f9900902a6052c6fe890d1b7a403c8088e04a01f0184256900f1fd140466ad8dfd1bc21aa470385811c060abc2b7828f148d24360a98dfd071606342f381bf037a0b6409a81431c0a176c256900f076e016c69a8997121a01fc05e8028a01f1ebc41e87e52006381a806c7990fd940268048dbd1bc2402e0e58dcea013179c0c681bf1b4237cc05c8a451b4202e46fe84af1bc2373c1b883831505291635284da8f670e442de83ad075e047c014873183fa027c05e8f648173378435786b509fa05647028e03055e356c25a828f1489002602d838b095e0edc09687b3001220cc39880b8a00b0e441d7473b907a1cea7f9d0051fe53ff63db8ffd0d25401e2fe86109e3317f478c44c98bca0e4c264500581d6373a801c56f09dd400634a85aa9feb01547f44ff39bfe40047fa8de11fe636f40e68dce9fe71aec6fe8e05031a179c0df8f7b056a36847f98f6f1be53fce2ed8ff2a0031ac47fb4fff8f3220e2404c83f101216327fec7fb106d3fee0c681be8e331c643d54ff9907a20ba7fbcde11feb078c6e74ff380aa0e2c25783b70f5e1ed441e88210e4a1cf403d8003025d3fc616a81be9fdb0e447f64fef805e3e6a7f6c04b075d3fae2f38f7a9fd30e2c2ed84ad076d3f9e1b6856502e93f963db8fdd9fba17da7f1c51d083d3f862f486a71fbf16843214fdd8ff6204a7cdc3890b6e11f41d044dd87263e6a26dc4db0a3613727edc0751e4d3f6627b8fd788d213627eac47f07413f4e2e284951f393cb61c88f2c825b0e2c1db812d1f9a1ed21e0c5db096a0eda171c5ef00d20f02170c2e106360b8a7e8c05702593f3e3818642899313241e043bb87260eea7e6c8210e790ace03783be855f0acc18a82ae9eab01d47aa4fcb827a158c26c4fc9898e0eea418c58d0d1e202441f88309f8f146428983670e053de634f8f788d23173c2d7865b0bee203c41e882f0d213f160c5804503413f0e424875f90461d7a3b1c7a10ec53f060f8823e835317240d44fbf8926149a7dec08701553eee2af817683830d941b481c09f730d8c16d4f29847e1b347944fb79e8a0c9c331827e9f2f0c447cb88408b0717c40e045818b06144c2c04fb590b61e5e18887a10f2d3ece1658fb190aa1e0641d87809f5f021c0564fad88d61992413c83f104d3eae0c781f900513ea61ae837a9f4f006c2d54fa5871601841db4829904220a27d1c18d0bda16aa7d0c5ed00ce06f27cfc3e9079e2bb23e9c83b0fa53e761c88f9b80820eba7ccc5ab0daa19842934f9790a21e327cac35106f10e7e1c4839e9f2720f43d740ed81be03b40758cf28cbf1b5432f4f91871216c41ed839e8cbf197c29346858d0a1baa7c7c3ef0a5a1012059c56506da1c12057c0af001e02ca797c3651e5d3e361b086d30d2a1c0a7c5c33b0c1a1b827c4c52b09d215ca7c3c6d10a8e19ec3774f858da60d8438246ed8a921bb21c2c18b007e171c15281a687070e1418983829f07012c1d54f818c060fd21e1c07307853dfe36986950e06146c33244d3909e1ff21e1c39309a617bc1e14f7d8b7a0ea27bdc18d05a606fa7bcc3670e0120ae2f381be8fd70e4c2f283c08e2f1c5c3f584ec8e0f1b4c383478b90421e2a1dec39307791cd62348526800f170420d83a88003001c00087348e331c644154f778b9201341d64f758ff61eaa39ac11b0e6a13b21dec4c907791d362f28f6e8e371c6c3a647398e361ce27b9c8210fd53dc61c983bc9edf0e4c1df4f6b8bd617cc1284f2787263daa3e4cf270f913db636981c10bda17c43834f6b8be60efa7b4c5f1037d3d9e0c681c09ecb0fcc0474f63823e048c0144f6183ee09527afc545093d3d761c983c29eb70e4c2f983c29eb306342f981c08e5f20cc3974f4986860e0240cc7590f8721443e1473790421cda3bdc83310311cd67a487348e471c8c3bd4f578da21bb23d2c83f0f493d562f981be8fb721443ed471f8e3e1f223adc8450eb51f8e40187e28e3b1c743ef4f538f0220ec3e34f518a92109a7a7c3411e853d362768f4b8f4a3d2641f87e69e33163478c87a28e031b4c3804f478eea20ec4234f1d83ee094217ec2fd1e390436062810d018e00a27a2c18f03220c9a7a1c1f7044d3cc63658f309e670d3c7994743908a1d0a79bcf3706f13d0606381768ee721143b94f3f872a0e5c2934f3d88ca12ea79dc2731e7307dc1a283269e6f210c3ce4f35847e0c341654f3384e20b2a798c53d0dbd3cbe09d81749e5b17141d7474f907a1d3a795c85b06f21e7e391879e900f08fc3b7c7230edd1c4e38988070b193ca679186fa9e4f208c42b4f25847e3c8e42b876b90461daa3b2c8510ec93c8623484a090872114421484f90a2213a78fc091044d3c7619f837a9e370d141114f19907a201a390c7210e91) (ReplayFast.packedGroup 6 0x1d7c3ab4f918be206f27c7c1cf1c113e2e0858fd09f0711fc27644ef9fd212b42774f818a861b9a7bec5ad1fc93dde2d685f69edb1eac4194f69902217da7adc36d1eb315940bb4833806620ca7aac5b707413d2e6e884b11bb53d060208f3b8b7a0eb2277c7b51ee613ba799c06701013cc635b84a0901b20346f28db9039e3722796c49f0a421082793c2fb05c121462af81728937126c796484580d23dc241fc0690fd520ee2b28178906b17ac7ae483387fa3e42411c5c10759208628d84a0901b20346e981cb1b8120360e981e51b6d202e2f681bc8e6f1cdc6fa83c51bd91cde1ec83cd1bd1002e39b800a8cbf3cfc32f412d80be04b2401c18d1ed9200636b8526877f0e441df43c187160f023fcc6cb1f151a1636886848dc7112c7c741978d961b8a0c1c183032d0e761c4839c87470e241d147f785d23cca0d9c18503650ede1c583b68f430da47a046fd8d9a1bf237cc6cd0df11bde36686f68dbf1b2c36f46e18d961b8237dc6cd0df51e1e3d087868e971e843a547338f421cca3c9c8030f251f5e40188008f7f200c3eb479990061efa395c7990e551ef641187bc8eeb20ec3ba475590761d523c8c8450f211c5642287148f7721143dd479590a21e523bec8510ef91fd6410883483eb20cc0fa47cd90661f32396c83f0e591636406858c8fe7202c2c645118ff214423f8c7f30a211fbe3fa85108f2b1fbc28847938fee14423c8c7f10a210c463ca83108f1f1e4418847578f260c4238ac78f062107d63ab81f480171c540054e078bd60eea171c39305c538161ea8ff485670e4c15941c1831a07020d4c18b0351380e36a8fac9bfb0e547c046ed8da21bb26f9c3911f050ef603983bc800f0e440034de187223df2332c6d50cc908060c782008dff1b4c37f47038da61c0a382c6d30e0906f60c681bc837706340dd43f5872a0fd20d3c18b034d068e0c581a2834b062c0d241b9831a06e21d5c39107550ec61c883b08c0f1b5c30346eb8da21baa374c6d10dd11b9e36886e684ff064413f4473872e11ca0d0c18b03411bbe36886ee9b9f0cf479843ad87220eb21d4c391075136860388f5a9ab701c47f540b38da602ca69ac0751eb116161c88f76877f10541d64003877e161400181511ab51fee09980288cbb1974353422b8b621eac69a4225844a0c5c11545859b4216146e783bf00ce017c7938df28b0b373c1df87fb0b0936f67cd8f4b09e11d4e28883110ea61fda6adce031bc134d601b8d34906f01a4409c5eb1edd1fee0348f268f6f0d8c79d47498e920c443a9c8030f2906fe033818d1f4217b41228249037d1cf6033882a8d1f1e643a945859ab60efc6de8067000637cc39e8dfd07a617447aa882b1c0a12b47f487b70ff6204c41b85f7077e019c4158e050b0a1a4c15a868e9c030da40bb473d8e7a05641df41bf837e0b44193473d8e7a373e6de8d5b9b9e073c001473f858a1cfa3d5cfdd0f551cf67aa8d5b000637cc2e883bf00ce20ac7028f691bfa0f4c2568fe90f6e1ed43fd8821102620dc39e868f056a0b4c1d78da08d1f0efc033882b1c0a063400181bf0bda380470386f10bee16143474f69877e05747aa473f825e1a4c7ff873e9eb7063416c8f689eab37840018e0383ca373a6ffc18d05aa17c40dd482b831a20aa6f5c5ef1f911f4642287d09a6b0e242d88fd4907b0e2c41e465f8cbe149c0898472987b01d47ad410f821e149a24cc4991f7d0e861c483a08b0701c40c682d90b050efe1df8dce9073063441c483d895e0eda1dfc3bf18791f7e28887df10761fca41cc2d31ea920be0378f5c905717c47f843bf83ce000e0018dce875f042c0974003875e37fc00185e5072607341df8c3c904b1d4c2c687991019132603984c8875f37fc00185e507260ebc6de48178a8a12823d7c5e50ea30e4c1dfc069077d0ebe03a83be800737fc6f987af00a2000c61e806500ce018c6d08dbd1a6a06142ef83af1bc21aec35886b71bfa381470184af058a196c349883510421d440d982311b9d0ebe3d78003187a019c8058dbc80071ebc006801d1be6000c6ff83d5079637f46f585bd0a060eba3d9c83f102d1ebe6f980031bfe1ebc35d86b11bfa381c70283d5095a30f40a882fb1b42136c2c0856f14ee24ac162882b1b791ebe6f987af1bfe37846e787b30bce20923d9cdcf000637f41e38deb1bfe0f5461e8de10f6620960e58dbc8f670e442de8041075e0eb40c681bd037e02043d988250d8219d42d5863b0c2a194a412c2d902c51ebe6f08df31fee30f46e78dff039636f42f38dff0d5e381435a8e030cb606340df8159056a356c14787af0fda37ac2de85031f391fb62db84830ce11ebe6ff86b51c06000c3578e050cb6176c412883d105e0ed4349478d841a16d42009006826316f409844a78aba15fa098c4971fd902e6428878d0621000e6ff84a700a2000c03a80731b7a368405c86bb0d621adc6fe8e051c060b142ee84b10cb61a4c41c87990e7e04c205cc06900ea36f461e81d11bc1000e25380511bfe37cc00180b900ca019c6d08dbd0bbe1aec35886b71bfa381470184af1fd2196c1628ffc817337fc25380031be630f435d86b11bfa381c7028ff5095a1ebc41e87e52005000e6f9800300ce36f42ef8de100ca368415d838b00a202e46fe84af076e1ed4410873d0261000e6f08c3d201e)) (q (ReplayFast.packedGroup 6 0xdfa84ac34106b9424e23484d6a1231be47d882c8a11f06b4164508d88be160283ac53d20e9422e1f78440a1130494156508786060e0a842c76b0f05420e3128f56a103212c3eb8572a0ff189c0538226a0fb157c797475784e206b43ab907b8ed608ea7dac6cd0d1a09c47da42f986b60be41bf504586d2411283cc5ef077541de2ac83ef20d941d61389073866e19b408c82970ef21dd4390884702da065c0488609044d41c631b86faa0cf419c21e506f9e8e0a5a836c6fb0f921102835c609080541a61cc8117093d419e3e486fca0cb157482150638c6e414434690390df9418617f8382a0bf0fbc2ac84650fbe414282ec79910b1416e33e86eaa0b3118c3c850578f26216282ac55b09f215f2829c67b0dd53ed67da86fc86bb0d741c050518ab20ed434684e508ca12da827c68d0df141360b682910431412e13880b8a083156c8205049866614cc04c9047823205b2821c4ff208541160618fbaa08714fc2be504189e615f281fc0c304a940f62f381baa0771dbc3e550398fc6216281bc5ef0ea140d63cc884aa067171c0d150318c1a1fe404c902f90921ef4203502d894212740258822a05705ac6c2502980920682813c2f90705409634482dea04716fc0d1502180e63dc280ec47f09e23dcc01b87a920293d3623f80371e9a0e82805c5bf1fa300fc0d24f7b8f9e12323a9c4650ea53d9e0368f669eab08fc3b587569e2715743814e5980de204a655c4831ea91c96220871f0fdd09162e483be80130914392880b00123962405c06d101500260048f1319553c5e05c8759042d3a5602281a4898b172426242459d2a091472c8009039a32aa788c04920153c162b181769dcf00340d34ec18086049a708c5c9009a3ffa6a6c0711ef534c602485c7054e069a5f7c7dd096d0b4602383aa8493172402683b0848b00246558d4d1d2a1c942f690211e2219247828f1720463b047e881bd0c8209140ec8e10848b2fbc39285ed1ff60b440de8249048a0c9c78280091956353474a80d70b7e400c80e82a1008a3b9c21181a31a6204041a0834907fa269c4d2870b130d3f4603a8fd0a04700240f18caaa04300240f38caa8403181410044c5809a4012261c4c50986149a80fc5bd077d407602690028937012c24d43bf808e0efa80dc4652033101c809c7bd0fdd402e2df8fc98546069a786c0750e993be6039874c9b6b17941594d9b87e2181a4f0c27305bd1c960048cab13c2402c7888d9b0e4a34c40228fc89b373a540048cab03c607647608e11009a3b9c35d83e11e191c968058f11005600340048cab1d2a07340f181d901c239647608e110bce356c0248ffb1b6a366c15a8053021601ec392873b025e12a43f58ef9095e1aec786500b8012402c655500d8be606f2805c1e71d2927860048cab13c23f2670881d91d2927860048cab13c23964789c1cd1d292786789800919562fbc74a81e71e22400c03a806d1df210ec6a64009801227840ae8ec093c33a544f081cb1cb1278674a89e11f913fae24487d30fe13f762e381a693c33a545f7901703ae384209bc51309b10026004806913c2384401f8137034e3c562c78f6e826f3a5400481371e2a3c427cdc3451e853c560f281cf1d8239641799008826f1ebc0044057826e0452004c0091df2015c07a80fb1fba3532004d00d13c2384401f8d310012069c1a28fea80133c3477c80091e220f4c2e889e11c2217242e38ee71e2a1b0c0198f9b0f463e4c41e81511b693fae8068f43044e002478889e11c2200fc74a9013063a0c8403381b9037a0bcc16f859d026a3eaa004cef913c2384402b8f0d00120f1c1e68ee71e0a11742c2400997de278470890171cb200fc2df81a700ae3a540048d4d01ea3fac69889e120163842004cef917de278470890171cb2177c02b80cb1e1a3a541188009039636d40a88ec0a02f00fc0339002a02316fc0d2500d93c2384401f81a1034a16fc2e383010d85402e151900c9fd7072c76049e180ae3fac07c8f0501ea064c1128e951a62082480889e12015404603188130e9a1942805d0111b693fae6a6900b1e0a10cc77c8069086a3faa4f0c1291e1a3be426d84af079a2782805c0571d2a03ec698816b1b36055c0eb8ec08af7146c2bd4057a016015a80ac47f0741402e0328e9517de4044708803f02a23b040f281cb201540460ed81c303ae3c4472c8d5b1d813f260f28f109f17019404040579f9234c401d80571faa3be202bcdb5202235347e48d3100763c3402b8f331cb1015e257805700763a542ef81cf1e2240543da8fcd03963b040ab8f8b1b35405625783b71fea0f1c7828ee70b7a0efa809c1cf1cb140467e48d310076403e03180809feb12bc1e683b69f933c347fa8d4d00c6024474a8081008200fc7738e11044a08247e480e512953f261ef83c71f923c42806c16b1b35402e7888e592007179c2df8fff9ff606f40d387b703493ff62e481a69feb3a5406880b51e1a05ac6cd81571d820dc47fa4ff7863a089a7fac17102e621441af8563130a2634273898a9fe717240d24ff1907a12bc38bc7170f693fb601f81a09fd7204c7894fdd88663c127eac06901013f462198ef89f931d3477c4fbf80820202214c77f0595108e211851708513d9e12585ed1ecd202e125880a9f5b0d9416f412b821604aa7b6c5b11ed920f602f883c9f43) (ReplayFast.packedGroup 6 0x2ba40f28af2a3cb2b9c5bb81e91705034e60a8bff01a6317a8f1c5f100da06f28e2d1c51a0d47862398526a3bf1df43a051dd89fa34d2877c35921dd476e7198c5703ba371a877c6370ab243bc79186fca3b300ec11051d784aa093c2f691d580ce3fea8e9c47d1d514746633917b1c4d3ce61b48f38a29318848a451cf8eca43be31b91ce82931a940a482de9a6b43bc69a81b900e2136a8e7c0b7048147360a38172900715941b68802a37b46f453c4f358aca02cc8aa817502ee18c43448129016a3cd28e5c3470cfa453c30e9190a3930d1c86551c78d06049415751c5819a31d28e1c625229d47063138224883702cc31c841aa37f18a437751bd835a28aa8ddc6310d1245d2838c55920e146e6023849ea36f05540ba50c79092431a8dac39b19dd46360c8918ca00307dc1b58641200246242f88f1ca3670bb446a50af8a2642ba8d8c6d703f60c9a0cdc34503361a0415547fb82721fea866c1f121993d661b680b51eb146be34082aea35b04cc84f51ab88a20ed421f4f8b82d23e2c0b151a984ea3ce28d3c6810d85465e0639196a34b066409082aea34706647d751a18cb61c62043c177010e45fa8cfc071037946762a58526a3371a7c8aa43f387e645fa401c80300da3d628ccc1ad05da38528cbc0c50051465608e8028a32709dc33247198e3232aa8c8c2ab055a01240d2518f914a22a42d5518d84ea00a28c5c2ed11b143368668740a2cf097c0f8833b0a72183404b91670ec21e64860518984a2462412a426b84ca09ac4e0518786a2461a8c4c06d1ff5461e1a78a02a30b09dc193422984520ac28c1c1fb0b5546060cd8224a2ff05d40bb806b019145f633085aaa2f7019c0dc5179861a08ea8bbc19904490a7614e8326a2eb159437f50c1889a43028b3c60d22cd45ce0fd8d9aa2e318c4059516f8ebe440a8b6c125094545ae34c811aa2d316ac35181b705b908a619082288d471a6435185aaa2cf025c10b51658f321d827d6c2731f5945261a2819b0c7707dc111411b8c7618fc2d54035806a046a88dc3eb22913cf62a78f3c9eef17347bb50158896446a183c549060d3fd602f8ff4806f00dc80a41f5830e07d2827c357209d453e1a3914ea2c701a48a051238b8e448a85ac53521693fbe1f08fee995700dc65550c78676431a8b0c543214d37ae1c98dea8783017c1e0515f86be3eea7f9c04d1fe543c61a190f0835301340d4515d86be442a8adc55f0a0215f2827c557209d185634c86a30c2915e62a0845b0af145661b2827302760bcc34f82dea2af1904059403186da05da005c0830062002a79ec4e31e7945562b2836d0e05454e1f785330a2142a634190a8a2a304ec1b282daa29f19f4374509786860d7c84b514d812a29fa316c62d0dd940061b586410e0120ee34d900088370db42b280b30e0618f4800440d86da20ea167c40d0836149a166c2cf06120b328a5c1c102e9443e2aa8465221e12e208dc4810522046a8a4c5b10f563fba10ec5c3043a0692708c45d1e6534e603385f11c2134ce6998d39038e30527d3c01d1f4d087e022821e8fdb1ae437547198e321fb28a3c14302c5087e2e1821f0349451617d8ffaa2871aec15651358b8a44d28a0c0fb0076020289fc53d067a1b82806c075201944f641584d88017002c08d513b8d3a1352898c5c1008244c289cc9930132252a89bc6730cc944d624a83a88b43168431746018c023e8a899c5c12263104c1d6512f8de22aaa896c5990c5d277e4a5809513bd44ae04180d1013544862f69121037944a640e8f75073d449e2f381bca24b131c16f46858a8e0d1c3424717895a1c5c7f45123854a068a890c63f1edd185630a861f0b55447e2a986cd0a621e4288ec1fd04a9446e29690c0a233187430985aaa22f0d942b1814902e944562a785531541444e1b2813b02e144462b1813d02e5443e21f910d8e3e1f82885c563027a05d2884c3590c6e3ca20a2c365028a05c2183c623084d086e290851d09b1085610d83070429441e0be886ea20b14e481790c6a2070cb412e91029e8f3d1c14d42578d3a1584381425384ae0c7412947f98a5a42043fc510383e2085a880c623083d43fe2328794a1f3190487c50fd88023aa287dc5050b0143e61b58704894f150c25350f78c6e08fa87ac36105f943ce3be8770a1e3150c7ab4f258c6e3c9437e50ef8be206ea876c66d052d42661a1854321321baa875c3431ead43a628a84d8a1cf01b40dc50e58132085a85fd0bf108d438e3ba8294a1c3170c0d250df847e40ec220484d86724124336874b109a431a86ec1f11e2d436e3308472842702e43ac8212a1b319f415550c3866609c417581950526430c10d50d78b86068a86ac69f0e05434e0d68238a1a30a1c0b650cf88b6150425350418a7e4102866c765047d432e31186eca193151c1a19052a18f183429c8196a18b14e43fc50c38eea1d72837c66d20dd43061f78406a17f1f4c24441b5836a3ee285ec6210c2e16aa85dc07f020d42e61a986f8a16f0bbc7ca50b5866e19b436f50b1814642c2852c349214942ce282908ca163027401450af8a3a1092856c3ef0dc242ae81a8402a153049425050a78aba15f2837c33720de1b7a852c5432105428e2e283aca14317b40dd509f88da045284ec1c71c3d426e0b6874b0fb142661b0855d06fe1ab438150978606))) (q (q (ReplayFast.packedGroup 6 0x6e40388172845308a41d552cfa59a327663d92cf1939318e6318c5b0792317296bc0d101ae301a96ac5210a2e1282882c09722094b460c592d0a3470d1411191a3044d0a761d8829d17062b9c8f3c1d516c147968f391e4a5a733cc7d75223867a276a8f3d1e703c6079c5cc4e1fa4460882629cc531c3d4b369668edb07963bba968c18f04454b3e1e48c8aa59b0f5c1f18ecca597170c31752c9898a108a02bc47100ad4b1e8738f9113c14b162c283a91be61714157529f98be074470d5229a452261a8f8c5bd20090a7e8278a5e8453013411440ed868a0a7a073d29f01da039c0788bfe98a747c462981cf03ca3122629d1f118a6072c63845a18b261682961c30102d131469618c51038630fa961c1d9039a36fa960c3ad002616aa021c04301610296052802880af09d402b512d8b1e44b295fc17f02fa26128bad17506da0f0c0ba52bd8636045295dc261076117062e083a8a32b00f48ca52b98242013a95bc069240300fc04042a1807e403a14ec2a1053937960be897483bb077495b8de50392078490052b783ba07a40e992009bcb30dc0ea8db883bb379495b81c503ba480295bce31038e31c26f2cde51b8207446204229868a011c02582289c3f4adc70a8e1f03d2311a95bd2b718c6074c62c52b783aa074473452b584ea047408a522992ba09744a64947928e48a44de826912b1251e1368946a5673a3467a820f1ba14ac61a782c89d7b399c71782331d79423e1aa908e928f09841338946a55f153c25b51058c1a0cec882522984c6096c4a440198032003409346758cea48a2926c54724994ab612d81f104754aae7f990d725533f1421152a78a063d8c0b452a584e249ea951cf4b1b3d4a861d684a2a4d304441934fb781163eda16bd26914a9044616b8110a38b47146a3529f81da30140728c5ea53b05ec47b529b82f623ea166c1ad047a421416652998cda04646184fdd9fba069c2e186e881a7003c069525f82a205d28bec36124bd359679f917d0a4d355e6b28d790392355a315c62b0cf21ba294bc17b147d142666f8bff03aa33da088c1110a114a560bd8aa28a13198c13f428b84e20cd40f88355047e3d543b387690a121d0c3ad878102da084414582caa4f3156405b9278a41f0d5c346920f1f62423a823c3350a6e411a949c1b922f601c40af52918a8e1272795cf2b209d491e3419088850b491c142816ca51f0754713528d86ae483a8e7c359239d4a2e2b18fd6a51340cc86b86e8a50f0d0c17c528586560a5a941c04904414a061028292a4ff0cac19689c69f3317bc7cc527d84de3d521f9c51d07e5499e2c79266a4f707c41998714a4f318dc9324fdf8b363f7a316c3490c5949de1a48326a1ab054c0ba4239861a09bc86a8238a4eb007c00c80c8a4e70e9c027527186aa412a937c625244e1ba2936c271052949ae362865d8cba1b1a907c557241d49a61748a78a4cf16443215213a42624d2829c54720a549961f7844d0881498e01d80aca4c30d7c92fc3410701497631186e6a4b71a343fb525982521a243fb5257869e0d4c53d50e3a1c61e3a055c391072a02ac18346298a9218a2918c67b246118a631492558cf21b9a929c5e50b554946344831505bd493e2328486a49b19ec373428585160a147d0cfa10421491e1999246a4971dd43c74287850e0842924c5030939091e0f8835104721c540d5826f22a1022e123808aa48f1d043a380b90ebe0a0e186828304213ece1ab868d1f66413a8f1d1130276478c8a842418442170c120524583ee3d0c921c2232483011491fc5bf034d0c2e33a8e02848300fc0d3423d84820c2c11e523d8d4a050c486900d23d948ee0f78714a1db046487652398cfe1b1a91bc53d023241ba91ac4691f9548ce05c81ef044d48c628186c0a45f178c3534ffd809a3ff2916c7450eea0a4a915d22b146a0bbc531522b85d60bb451f52298cfe16aa913c227044648960228fdca447008400980aca44320047d34043808a010c15440ab80460054055426b84d600fc154521f95f21b6c57a521d8866351a90dc3990811486638589f6a42f0ed473e509d8bf2427290ac8fb0e1624fa909c8f70e1624ea908c18f031a0942135c2a904d606927e1cfc30431483e34686fca41b1cd4038824ea30b1b548c24cf380860114157473584aa093c2f68ffa84030d1c82d40e38a8a1cd2069c00d0191022e0458200819b034c07180cd01b233ca86ac1ab05b505261b28148922f245c48d80289d2b09ac74a82a886cf0d9c86a426b8552171c156425f84d6097c508520b8c6219528c8c2ab0b864642792c5591e49482604b860d0429097e132825f13b1481e0f88210a40b13d479052038882143425d41df83be387a8f1d1e305bd48066248c3303be314a8ffc63d0e0147f62918519093d1bbe31286eea13b17c435f43b18762374c84e8c6287630ec40ea81e11b6d41b62ac906ca3f7018c033824ea3f304fc0da429f86420a7c11151f784da098c50851f598ce389c0e38ddc876330d40e48c4684930ec41248047044147ce1a2819923b1051e2b1814702f147c60f181e7039a38c28f7c1cb189511be23786970cee464a8f6c4fd09b532a662b8c67039e32a28f5c27305b5351663380631a8947a613181ad188d01ae0ba806b02ed35064208c15909e413a071cc15196e038c6a051e7a3ca) (ReplayFast.packedGroup 6 0xe404d83bf07ce17ec80283ad0a8a00b4278840b0996078c74144cb8bf6178c83c874d0d2e132c267922089e3078c74443bf992e3c3462b802d0396319a04dc083072240141d6847507ee026c1e683d51962326c80f91330c9230446568c67195e08342d985fd0c22206c41481d7188a062c91f81a505020d1433882270cb2460a04dcca703c63a42041c083194e0f2c7714083878e0f546434039805a1abc01c809b01060f1c5da8e7b03ae072c6f890171c790e8e1d18ee3078a3c0a1d1c3b3079a3b62167d2f31c1903660e281d725fa387204dc0390bc600b4357809b0ea23b4c77a83d91db2450474180670396391204dc0390d521abc04d8ed31dea3bfc69085b707b211f40198ed90c9619247418efb1dfa1e3420083a31039026e2f1875080a746cc47b40398bf600b41c89005075a00e404d80d900a6402c1df81d7059d014e22e85450bf6178c31384250ca608941f8818b00a503667ea8f331c8a036401644938216002a04dc03901350b3e3d78e828137407c2fd83ad0722178c01682cf014e026c80583bf03ae103e0e28e26877f1ebc6fd42cf9faa3ccc72280d983963a0a01cc6af005a00e4041c0831d21026e0c6806723aa3e4434c86150236194a041cbe10396075c72990171c19014e41d923f1f36190a01cc3cd00722f640168083000634e40298e4a8107075c744405383963a2201cc5fb075a01dc0168e110c9211747df900f0072397421d8d3e8073072c6a2843b1d3100b62fd86b10d5e3afc01c802d00a60eb40418c750f5e3ad41e68eb90c921174762900f261d020e1ea8eb51e1a39c40e68e3280a73afc006804118ea0f543a68eb4805b00e435886a91d8e1abc75f85fb005a31d46bf8053010636c40328f4107ee3efc22e8eb90ada13c422c87cd0fd1020e3588039005a31d43d78eb50bf61abc75f86a91d8e35fc1c885e30106019c71985df1fe1020e7f885df0bae38cc762818d23aa45ac7c840538d6200e40168c750f5e3ad42fd86af1d7e1aa47638d7f0082032c7998e330bbe014c7f88db080a7032c01c86b1005a31d40328fbe805b1ac42c38db100a6026c683802d010601ec0708e7081071abc3588ebf0b0e36c40418eb5095e00e43548ec70bf61ca47b98d7f09d9026e35880831d6a00e480f8eb9243a1ac401c901f1d721abc75f85871b62020c75a84af0d523b1c2fd8d7f1b7a1f947c9839d1fea38cc2eb880b1d89020e35880390bc6020c04d901f1d7203641598d46813701dc6da91c481071ac401c86af00ee161c6d88fa51e760fdc02985fb059e3ae41df91331b6a341c7618d47005a020c03d87270e5a026c1068e70859f1abc2f186a90d6217ec01c858700ee3e9479d8447225240145cf82cf081e481424c42cf807217ec35786a90d6201dc2c38fa5200a178c79d9129092615145cf91d3059e481626783baa3a717ec2f1842520f21d341f886971f4d44a603b8fa5200a151490283ba9f4b012c0b24d7f88ea1204802804b1afd161e3588da11c661ac40e68e7080731ac401c8c751ce203ac2c34dbd895e13b22c3c6b11ce23aa43578ebf0d523b1c01c8c751fde1eb4395802f26020734719807b00a6161a2c5c7df0981161e6d08db080731ac473886b10d5e3afc8948eb90ada00e21cec5df1f4900e635486b10d5e3afc8e98ec71d5216dc98091291d7200e468383fd073a1e9c3e680e908b100e635891291d724c043548ea90d5e3afc01d85871d863b1c10f8de7007215b46de45878d6244a475c93010d523b1c75485b70d5e3afc8e983fb073a1e9c3d4877b10524c44308858b0ce20a042c3923f1bcd161e35486b10d5e3afc8e98ec71d5216dc98091291d720fec1ce87a70ef64c4430885870f463e4c2f181c31c6636848ea8db10d4a3fd498253118406082c8058de6a2534c0435886a91d8e3aa42db864b0c923b0c76291291a0e03ec9885129880200cc894878ca62300ec8b1900f1d6a4c3e21d8d46a6031ac475486af1d7e178c980530d9d6a0f1c7544ea19d560f1c7504ed99db20f1c776530b8bae1c4a984c3b51915060e01c8182a60f0ed474f4a499572453c5245305907e3ad2981c541214d474e8e98ec6a6030f1c1f08c750ea23ad297fc53f09394bf672283c71c7931ae63483c718d5312e62683c7189530e661c83c718753dd61e58dec87473dd41d152fb8a8a127297ccc3d0d4a40226dec47d1b79394672986db1ca13b867708ee30db63b7297bcc9f194e1b6c65152f58a7e127428d857ca5e737ec1e38df09e4314fc2798f20a11309cc1799088a5e3188c92643438686432a977c2e906f14bb62f283ba8c3318646cd50bfa16a19b485f52dda5ba0f8c1eb8e729dcf06ec0dc858f1dcd4bae0d081a3001a163c7fd5223865e488a315c3490c5546b608f91aca0e30d64838515b8a7e456a839c53520e51d5e1aa87569f6b0d5c7da52e986ae27fa724c1db03863922973c6a509a929160a18a44a5cb2a242738aa0a4470ce491152b983324ae2971c4fd1eb9471e18091c6a5c3005c00680b0923f139c274891e80af047402b51efa3de38a40e68c68a3df078c8f74c0598b6385c0e88e60892b125415640dda18a2522068c0cd01ae034406e8c04a5af03bc0748bf68be717cc2d54cbda5ae30740708cbca5bf31a41e48c6aa5bb39e41e58e80a5b73a941e58eaea5b3)) (q (ReplayFast.packedGroup 6 0x2c2c4a58af300d23c54585894b15e601a401f92b707261b5c29286d50a3e0c7c28c8323031617cc7cc85ab034e2dbc5f485eb17fa2f3c1ec8bdb02a605745a682df17320afc2bb4bfd830a0a041c483250a4a0c8c29180f901f62c84586808f00b200a48ca8109022a2ce4005815308fe2f6a585c18b0b7e1f9a4a5c3e117b6252c1de8b0b20122fde5b781cd17052c2e359831f06463f6c172494b877a2e6418f8323106e07445b744c78daa1b4c2f784c6906f40248928c3c877f2f9c5d58be91672196c1df45f38dae1b541c985f2903b2a8431b8a0e892b131424b84948fd30f24655404d809a0c9418c87e889231b5c369849090371b5c192831f0da617ac72c824f0c851fa61229133044d1f9e36b86d50726494a3c6c401073d131e26386a68e9b2f6c1eb8af08e5b2ed41e58afc8e532bec5e383cb17651c9e5728b6907962d9232ec65d15e22eec1e58ba88cbb197457583d5174519761e383e115d9196632c8ba907b62f3232cc3df07ca2e922ebc5d7079e0f6c5d145d7976e0f245d245878a3e0c7c2c1457797062dbc192831f04a22f9411985768b0703e40bb457797062e6418c831f06f60dc44ff44ed8a3e0c7c0ba44998a3e0c7c0bb44918bd6190a16cc6d70daa062c1c885c90b5509362e885d316d105ce5df8bab07962bca096c5b10b5e2ec202dc45b08be191c32480af0932016c6958cf7181220dc68c812d197e05cc66b820b049a036c4a5424d815e33dc66b824d03ae3412126c24d0082343c1e3815d1a4909361268f3319cd09360e18cf682e733dc22f806719ce072c682815110a104b6324805b08be116c05784991812093405782a119ce33dc0e18cd680b7126422f845b015e191c02d812d02e60b645fb8e5918060f24600858503b62fea16ccc0b18220b6460183c907a6300460385850aee44d45fd8c0d0dce082c06d872c85b33f6c276417382e604b424c845f08b602bc02d915f0b0e2614133894a82e7126422f845b015e04b402d8173039e2ff4125858712b505ce24c845f08b602bc323812d1816016c2c3894b13260974393412d88be116c057849900b604b40b980af039e076c1508ccc838307041e483d31a19070668483df1a2d05ce096845f08b602bc24c805b0c8e05cc41b81c10b0a076c0e78ccc838307041e481cf19c105ce22f845b015e05cc3c641c1839e338a0b9c173039e32d20b9c45f08b6073c0b98cea825b20dc22f845b015e126402d8647049a019c09681db1966336466e817386ee036c394412d82e60f24096417380ce076c669406780ce4802096cf33007e01040ed8cd080b7116c5ff883719e2016c1e483d319de33d402085010755016e41b8cf108be116c324864719f216b40968cdf049a32dc02d85ed00ce05cc16c8cf50aea07040bb42d98bda174427085f7101e3e4c1db8fe9095233f42c1873d05b2190432e424da0fa3d9a0b9c5d11992175c2f68575229504b641b8cf10ba6124432c8cf50aea0564661874d199205cc0ba810b049a0d941b6812d095212d47f08cfc8e9b054c67a4659906e33c42e9856709c217dc4078f93107a33242af857d0a7e19641d5814b19de40746614659807e072466745d799ea13ce7f2883c892320dc6788b0307920f4c6778cf5008215d42bb80810756005c2488dfd0a4d126622f845b015e19242eb849919ee075466f449983ce116c22f86470c9202bc24c84f31a5634bc07583770e5113ce1eb86588933117c22d80af0c92191c3f3874d0bd6204c1dd8017001a156c6fe84f3161a1fa469283e10932343a3f4c577098513ce1f183eb0fd215dc27983ab160a130a3f4c55b1a1a2c2c24cc3ab075a12642e28f208e9b34643a683eb1a2d1f9e2eb845f08b602bc324864701d6252c4c987e70c1a266c878826713091f9e695878d839e33a22ebc45f08b602bc32486471fb6175a3a6cd1b1a42117c22d857701d60ddc39483e31a12161489a8cd31a3a1b9c105872d8db62552394c94b13261c9e4c2860d21e2266a32ccd2b1a5e0f2c1ea8d0f1a4a44d42c285771a5a335c37386db041603ac4aa45d78bda202c2eb8d2f1a5632fc67b8d1901ae07640f18cd71a0a16148918d0f1a5a0f2c36d8f811335175e0f081e703d233b46678cf1224635342c285d119f633bc88d8cf502e715d40b945878196116c0578bff01b62fdc3248c09101613b60e78bfc899f12b42ed8692877f0a3c38c410d86d205d4086817687470d1c2a1905a859f0a9491241bd9fe212bc2c484ed0ce2209c3f3409b894611a40a5849d0a26424a041c0830b0e325a01cc5fb0d52178c3578039002a0034009809b0096010416792f9037a3fec1d186a30c9619240ff8d9b0c0e4b546f042cf805a00e404d80410d62013416743a387460efc77a83d11e050efe1ea83e71dd90e8e6538c9b079a325a167d1db03a2071462240d987463bb476983d91de9026e01c802d0d5e026c01f80d925f20b3c0eb84ca81b300e404d803f0d5e003401683bf01b20b3a265ce911d060f1c73d43bf8bc63dba04dc5e3007200343578083077e3dbc2c340398bf6178c357803909961aa4016809b0d620efc2c392f9099e47bc73d44cf87c2133c72945879da60f8477a44f18396315a265c6af0bc61aa42fd802d0072026c2658ca71dea3c340e88e52899f073474844cb8bf61abc2f186a9005a) (ReplayFast.packedGroup 6 0x60417841bd973211f42db84e107660c6428f831f0a4604a425784d7037a0bbc1bd8a94899f16dc0058157167200dc3d48f7302a22d342578f82825b0f6c00585d1025a133c5d884f3107a2d3c0a884cf0bad13ce00587b10f4a00dc59d81570bad133e09685d107b6002c27984cf0d861c9c5b181e516c11c9e0e981cf16ed1b0e0a88b41039e2d0a2bbcb65039e2de2267c3db025a174427085230a32127400585770d8620f43da87f50e4e11f42408bb3165e196c26782b5057e47545c8858f02f11c9e257851f0766138429184d500162ab2361c51f07660f6c27085230a321274096857709aa002c361815116a22d1c256847d15591b0e1ed84e1025a15dc02886c28aef17441ed800b0e7a36842bb883d168a07945a145778ba2002c7f243db87b615da2ebcb9d03ca2e221edc5d707b61c9c0288be909322bec0f38b8a8e4f1acc2ebc05117b617445ed85d71752002c1c28bdd0e4e055c59b47278b621a2a276caeb03ce2de21edc57707b60554276468f95f22b84345c7ab195519667f283c087b701445ed857707b6175e57881e7170115de028857717b62e5c0f28b808b0f10dc3ca457780a2479424cc51f063e435224bcb9103ca2de21edcba90b62176c005838517ba17dc408880f0f4a3e4c3f483c1166e052c5a5424581f20a820bcc0491f91014602885f90b7e002c36b86d506320c7c36886d3031616ac122891310f22454920830106fa2384136870b171d01463248051093203dc12285e702f22e1c0e68b7282f3192c24c800b01ee149428c842701ee0c9418c8227063e1b4436981790c6e2ae455589e504b618345c242458b7e1b5c19286d50632062c2d5864b002a089c0d241798186117c1c08a1b02fe2822028c64b02e6014457a41738b7e1b5c36a803f2016019404085f91f4d0196192831900c9014657585b500a22be457585bf0dae1b5428c86d10a46062c0b98afb0bc61abc2d58afd093a2bc490f847d124d05ce57c8aeb0016196c0b98ae1009248fc14086d315fa487c52486490de22bda0b9caf91956120c3d48829129619ba028caeb001634c435a8ae115e21aa457d84ad1e99002e00581790b0a0f6c0b982450bf20142122c24507a20f2c5d2424595de0f145754051801605e42c283db00a219740b985bf0e5a1aec35a818b0daa1b5c2d58319063e1b44325837d048a2b9c574921f06e624021edc00b02f2161402881730b7e197435787290dae1b5436886d303162bb45d183dd176e19245e18bcb0de20f6c2f385ab0d6a192c4a28bc50db62f021edc00b02f216140288aed0e4e07345be417982e60f6c7fe84c5024a05e21edc1730016014418c831f0cba08dc35787290c920f6c5768bc316fa03ac1c086d317961bc41bb845d13210f6e11b845b046e1174005817300a2197411b872d063e0c641c086490d5e1ca428f831f0da646dc1228af715ce2ba43788373154a0b960be8990848b0f2c5bc81e3172108de29285190842087c20f41798632146419185230d06450c250417382f2002c028817315e62efc26283d507a21d345e78245092e2c340b58b3882f301440058f9f02f20f5c1e48aeb00b22bba0bcc05100163e7c5768bb707c601645d1406581f6089a02cc04d1fe5002e005806500c60c7c28f8178801700fc028800b0b2a069c04083910b0e0c6419182370bae163435a8bbf17560f145e7400b807e0204192852506320c8c005805907b60b942bb8ffc87b71494192803f0102002c02c801f00a20c64191818b046e05640ae83db21623a540d043db807e014429283250102002c02c823702ba05640a9831f011e02f426392c707b619641e28b691726072c5be4659960a05ac59743db96fe2e54084c1cb16d501668a080f9011d002e01f808100a20c9418c831f0646148c0c5802902120f6c172914101f2131c1409195022a054409a826b0e6a089c949913100162e045cb81cb16d9002e32c8b69160e2c745d18b31030a01641c4847f001519661e38b6516f2072c5c842e580a2146429182371ffa42a42624237846e0b945dd83c517990b961ec83c7176d08de5d18ba5079a2ea2028c2e5046e00fc03492b707260c94292818b00a2458c07c808f0052131c02b8844898f0c9418c81a1034e170c11343db82a6056408a405180a20b9411b84c7063e0c8c1ed865902a6057441b8b9103a62d921edc2e5046e4adc192831907b515de7e9858c898f4adc585832506322eac1edcff320fe1612172c05116160b945d583b99616062c2e485f317ed0b9602881e703aa0b947ed8b6485cb062c2e485f316c108de0c5805115d61724039c5f315ca2c2c6048af280a30e4c36b83250a4a1b5428f831f0a321b4c191818b071215dc2d883e3098e17cc7cc85ab0b9617ac1ed805100e601bc03483b915c60b9412c8adf15ca2bec57b82c5046e06145008a07036618cc345882487b715dc1f1818b098e17cc1ef83db0d1e302e5728c09839e2b9a347c18b072617cc19285250646148c01f92b7034a1a3c0a98159022a00a4858808f01f2206e5bf81cf16d51a3e5c081cf16d916360ac815d0559131e2bb83df07c6171c2e1858f0b620e2418f832305663c54028807300ea01a45718ae515e22bd457c8adf0ba6206c57b85fd046e163457d86b305b6131a2c6c1850cb60b142c6868f0365252e90f8afc8aef)))) (q (q (q (ReplayFast.packedGroup 6 0x79c8f340ef8daa1b442e38d3101dd018e28f831f00c501b60008ba300160e145e28cab02ae2cc2028c001001601b45d18bc10b862df43258bbf021a2bb401f81a7050207945c9838505462f140288b30821b192c5df80e983ce2df2036c18b07262c2c0368bab17c6170c2f98b8316de0734579803f00d24adc5fe81a680db3f6c28f831f00ca2d840ea806315cd019628f831f039e079c57280638b064ada002c00103162edc5858bcf000a2f442e185f3103500160008bb716162f3c0748001176e2c2c5e7806517aa018c1018ba50b62002c364806d16d6402403a82b505aa2f5c32d85cf000a2f4c2fb880f1ff21a4c2548834800b173c32d85b1071217f47bb86911022203c37a86f30f661e944048ff9200e183c0c3800503121a4c1fc83ff0dba1d4c1d0406d80022edc5858bcf00ca2f540318203174a16c4005812d033a05940868bd30bfa3ddc40887b300da183a086c3930a3e062c086849082cb2c2c5e785d30b62002c3458b34825b2c2c5e785d3030a16c41c4839300161b5c29286d50a3e14640c58f9902f216ac5eb8b350bd6196c6558f1917a501960008bb716162f3c36a86d10316171c69885f300ca03be35c81bc80cb2dac0e98b9480c700045db8b0b179e08dc00583190646062c0318b0900f62f440328bd50b8e34c489190330be609ac5b581d515dd019603280e880f71b5c36892ca80cb2e942d8840102ca1e94408806d00f61acc032407b8cce2e9428c86d10a462f3424e847d157d01b636d8bd880cb2f5c2e785f680c700045db8b0b179e2e9400580451f8a069414085c717aa018c15180511669018e0008bb7161603a45e740518b6232ac38c87a50b123da2000c051077e018c0008bcf00ca2f5403d806c81d32e540f28b7e80f7002c10f85c316fe079c0f281cf15de2e545b5803f0e7a05e42638bd707b62cd2036c051000219440318051077e00045e785b10ba2002c5bf81e703ca073c5778b9516d61cf42f68bd71a9a19645a4406596fe079c0f28aef070a2e52000c063077e014400585bf00ca34c459a80010d6a47f2032c05100c6002c2df80650c8a2f4c21d8b1f0dae1b540c580e90bce01b47fd85ab002a069c17a8bd916fe0c6418f807a81d3018c0288bd500ca19145e98b7f077e002c192831f0a32148c5b582510466072c5ca8f11166a12942418a1880cb0144329806300a22f442df800b0dae0c9436a8319063e062c2f085ab002a40445bf822717b2019403dcb9506fa0dcc470406580c60efc02885190da2148c78882cf166a12945ea84830db6249a031c3bf00a208dc00586d70daa062c03d80630b7e17842d58015202219141928319044e01941fd890880cb00545c2812d10162dc40e6849715e9018e1df80e907f60ff40318be3043e2c32031c07b077e03a41fe806301de087c03240ef80f60efc07483fd01dd03a603d80e90782087c586843300c62bfa1e0c0e900f60f045c18b0d08662c844058b6f039a2bcc07a82a0878301ec07480ef80c610cc2e8800b164603bc58b85ed03ce079456f8b190e7a35345938b131efa0f02031c80b06f6011422c8b6103ce018c5724459808a07540e78ae700c7018c07a808086f72c0c0e78b0081d303a4028865681d30efc219803300f6002c2e184ed17062fac074837b1642202c5b7437b877e014411b800b0a321b443698523039a072c5798b99070a05e41bd8be7094a2ce41cf84830f4e2b0455f87cd0e121162077cb21162e073c58a407b877e014411b800b0dae1b440c5843100f62fb410f85c30c5e2c441fe80ef17ca13b62e88f6c81df1b5448485f9217901ee21883bf001616d41fd84ed15ee0154017839f0f5a1cac5c380ef00f513b6304843100a208dc32883250632402c2198b25044e133e01f849781ea3eba1edc28123410efe0288ba5092e2eac1ed8bad0c8a0efa1edc051174a0efc1ed8609092e2eac2df86d7064a1b5418c818b0bc216ac00a81a5044e125c5d585bf03161b5436b85e10b5600540d381a510162d940288237064a2de40e68aeb01ea468a1edc05107b62e9224bc051174a10c42198baf1636202c2bb43db88662c6a1dfc431175d000636a86d10d0e1ad43548281179a2f5c23f800086f716c42db8be682cb00cc3c6412d88662c8a032c43315fd01461ed84e100a2002c36a86d100ca04b45d58af300aa0dec2e38d3123fa2ce4343847f054a059438b8b9917d207446d08b6e86f701440968bab00ca2bcc1ed800b17ce11f47f787a30f523e4c7b98e051b7a2fa45a68da117ed04b603284ed00a20f6c27080650daa1b448f2812d0b8e34c40dec2a523fa1a1a096c05107b601942e891e50b62002c09685c302f21a3c0f3911b171104b61ed84e10a46146424e80650ba2002c0968af903ce2e22096c12d0da211f455886db22362bf2096caf503ce2e12032c3db00a201946988385025a0dec0de8b2d03ca2caa1bdc05107b601946988385092e04b20dec00b00a20f6c0328d31070a04b42e8822a825b13848fe8bab167211fc0964001895a000438b412d9732138418c851f063e14645f5837f0afa15bc1ba8a9680cb00fc1ed84e100a2002c36a83190a321b4c1918523093a04b45d58be70b6e11f42678b99037a2d340a582ad16720efc0d381a1006e3d34147858f0b861ea480e84a90d4e01943c582b512da) (ReplayFast.packedGroup 6 0xe440f28165878e0f4c63e407b80f604240c3822b00ca16742ca8393003a00541c883970c96453c37381a70a2630e426a81650d623fec63581c51895061e33d82328213019403d8393030e08dc49f8109125e4c244978393072202cc32483b503c908de03d818712720e4c1c8808300ca09ac11b83c707a631f4325864918fe320436d86f119061aa4642426b80f6061c49c83930722020c032824d0c96192497b8ca10d521bc4652423787260e4463b83df191a192c3248c8f19221b6c3788c930d5232520c3c187210e0e4c1c880830e121c3c483810911e6139c984418787260e44041908712021c344a2818709ce08da0c3c3930722020c1bb8c6080cb01940c3424d87260e4464e4237821224c2119c391072e4a42115c91f125e139449241098ac2042210fc39711f6139c2b788f300723f2a0c4c3b5103901ee1c8807b03120f541e3839300ca020c1e98c7d072e117c62d8377043e21cc1c183b5110e156c35884d4843f117c22d8391002a036c0728c171f5e30020f2cc77037b0f7c646418980f601941c983910106062422f839307220f8473980eb06ee06f20c4c3930722020c03d806508be31741bb8189037b421c43941898726117c22d801501b6039460c8faf180501ee1c883930cba061c041818908be0e4c1c881bd1d9a4b3422d8e7f01d60ddc43e887307360e0c44086b700f506f61c88393259a009c00a8023079606f429f85410a86117c0568d0d01be224c43e902b0132049c431864b1dc20a9c11241bd872a0e5c2af852683130e4c645839118f619740c381bd03120054011845b18c203940568c06837b117c0c3418983120ed44434189a082156c4408f3f0736150443e418787260e440c38c7b19160f1464c418787260e440c383d107ba3b320c3c39307223b541e58ee882e713f47e5416587260e5c973406580ca0e4c1c8816518ee0f3463c416587b20f1c644406587c20192096c18703121c52086c53d215644fa084c393072e44ea077c3ef215503a63a287d3090d01ee1c8839725fd01ce3a5915280db47bc602406587260e441f383d51d95018e1e58e7e80b3405c325822480a3173c1ef822a809b157c2be4033806603ac06d8c1c8067350c06a8c60805f4b74631400b8a06128a002c46d25790006002804d00162e545bf800103ca2f3a000c04d000a00045bf800b172a0b642f381088017002c0008ffd054a17240bc85190a461284262400b80023ff418c8323092a001400082d90b963ff400582a5006601345ea85af0bee013400280011ffa0a945ea803305b200bc2f88bd70b5e196c2e482811022209c33884751f3a2bbc0f38b7e809b0164000403380020b6401785e7000a3fcc0268bce805f00140008ff3009a00bc35d8bce805f00140008ff3009a206a002c0011ffa1314002812506320c8c34182ac800b00042628585000a1724291838502f2057440b400580020014019802f0772000416c8bbf0bce2df40e68b68805f00cc00280e9031600042e485f30bea00bc019c001000a17240c5807315d9001622386d700020e4436a85c9000a3e8c16c85e70ca9001600082d9006600147f980630bc201445f14063800a00047f9843117da01463138584805f00bc7fe40338bea00047fe802f18150016304800105b217e40008ff3064a0c64113844705b2147c18f86510b0a18fc002402f80ee0c9418f91e503ce0a72002c0a7010d00060008fdb00a20004585810d17ed0006000803300a200045d1802f000a111c11b800b031616fc0318bc10b6a0fec1cf87a70ef60194101900700da2f0a032c001174600140318bc107f60144017800b0b6a0e7c3d185bf07121b5c36a818b2046404400a85ab0bce05945b48bc503a20a945c94051800a111c11b800100160c9418c818b00a216fc5858ba315da402c0318bc1044e0fec0368bc3099e0192036c6d70daa178448485aa80c700045858ba30b7e0014223823700161b5c36a86d30316087c3228b0717860ff45e589090b56178c8978bc680a3018c0284065886a2c72028c001006700145df805100022e8c2d88005088e08dc005821f00f62c1c5be820300660ff441987a70f4a1cbc408912b163a01944058bc30b9a17da032c1cf16d1018e0c5806300da019457a85c30be6302a032c06901de12640968bed170a073c5b881e51736019441a412d87261b5c36a818b0b8617cc2d585eb170e073c5b940ef831603bc5d685c30be615da077c00b0b9a00142d885f710221e94419803f088e08dc0c580ef043e170c2f9837a81df2c3c24b8435164501b60318393000a111c11b800b0dae0c9436a831f03162f8c5d5821f0b862c342f985ab17060ff45b785eb17ca09441198a1680cb147c29188392279018e002860900a3111c32b400580020014028860900ca01b40778bbf00c62bca077cb0b02e62bb2036c065000a0144000800b0dae1b5428c86d10a46062c0368ba3177e0e242da85bf025a3c440778b31094a2f1465584830f4605942d589270db62f2a0b2c5cb0bc2178c2f38bc3178e2da42fe865b030a1c4a096c001172600040f18b7c80db01945858b83039a3f6c5b74065800a04b42fa800100ca01b45c981e516f901b603191e480cb01b40318ae71fb60192036c0510b5a00040058aed00da1e9440885f70b9e093439e8bc6825b00040748fdb021b)) (q (ReplayFast.packedGroup 6 0xc1e1ca8391060d10ce1a486250dd10fee1a4908287f306541338dc8841b11742a4820c85ef0bdc96d8c7087b70bdc6bc43c187220e5c29d8537123624942818f5e877f009c00a8391072e049c33d854724910ee69258292870f189431d437d834a0aba1bdc36d22150b6e1bd82fb054e140c49282db003a04641b291130276231c8f580c3258d0dee1538503124a0dec08c88c686f70a9c488908711f60e4c1c8830106f6054c1be82f7070e0e7e0e08ea8870f0a9c2818925122213f4497839309060ed475886b51d5d0df6843918b11f50dee18088d9210e23ec2ce801d23163fec08b815f054e244427e892f05b60e4c1c8816b06f64c1c1538503124a244427e892f0726120c1da8eb11c561aac1628eb286f70e4c1c88dab1b5a332c1e280fb1b5d0d6e33e834705590bde96f83d707c63a7a16dc88d210e4a6a16ccdd91b8a073462142d5860605a2167c3371e6e42d2153c05912210a962898f2e85470d6c16d429d8aa2112c3fc426b8f861d02126c843216908de200848302d908ce1f7911e843f134c2b9420d872a0e44880420b8b02016422f8879210e05ec47041e587de44120c2c1db0386393206cc55b09ad0166843805880c70d7c7824059830a036402c806303ca23ec27388f302fa21cc07c911083cb079406c820b01b207941068393072e0822106c55b04170ed44794209827a135a0f2c20903ca0614119838284130074031818503ca036402c80150102117c10f41e583ca0e441c98ecf174616742ca801d002a39cc1048de91ffe073c71a420987220e4c0ed8e7283cb0e4c02c83df177e16742ca801d002a07947578e8103ae072c6fb8fff1c85079602c83df030a018c00e8015010203ec0f2418580b20e4c1048185078e0f7c1ec8eea8413036402c8063003a0054040908d210e087a0f2c3931a32055c0b58d8c81b301641c9839101b2082411981e483830dd40e0420984120834105423380c600740ab801502a2020402c839307221adc358845f0946136c115420d87be0f1c1c9820906ee3a02105c3930722082c1e983771ce5082e1bb8e7884130e4410541e583ca08241b884ca8417082c1e383d31dc9082e1c983911da60f7c77b420987260e4498641e580b20e4c1ba81e506ee398a0f2c391078e07061bb8e6083073a041ef8e7281b301640c183df07260f1c1ec8eeb072203640e083751d55060e1c9839101b201640c281830383018c02c8393072205440ab86b70d62136c25185810455060e0c183731ce60f3473a418587260e440c28ecf07ca3b2a0c2c3d3079a3b5a0c1c39307223a841e68e9e81370da4885406591ce0e6c47640598b3a16541c9801d002a026c00081a703060c0402c8ead1ffe072c72040598b2a005404d81a7003a018c0328301030606941a28001010206148a080f90c92192c1c180591e8607040e58ebf1d7a0ddc45841c19c9e10ec69e4185802a007404d81830b2a069c2ce8301030a0f140008eb71ffe072c72341858b2a00542ce8001003a0e447518fff039638da032c1830136000400a801d0b3a16541c88fff00ca3b6c0e78e3680cb018c00a801d01020e440e0806501f2450404d80010b2a16747ff8183034e0a041c383c91c9a34946a5818500c2072c75d8151070a0a8c6d98f091b2e120c24941c1802a026c000801d0b2a16741c98fff03063bbc0e78e4083070e4c1c88183037f070473f4183802a0074031808107260e4473f818301f219246a1843b1d1d026e1c9809b1cfe0e4c04d8df50b3a0e4c00e81c303ae39048a28eac81370e4404d81bf03833a2c1e48e76837f026c1c881bf0306005400e806301020e448a0864b08ba089467a8e7703ca3a320dfc09b003a018c0df91410c964aca0dfc39103073a141e28e768137026c0c1864b0411060e00a801d00c602041c8806501f2060c2ce801d1c12070c72691131ff5026e00e80630b3a0e541c8809b046601948a082250382060c5ed8edb1c123c1c69281c303ae10047268ebb113e3fec0df82f31ea20bdc1a541c187260e4410583c90382083476e420b9c12082c783423381361924104c01d0b3a0e4c1c88233078a1cdc10481c305f63fec71b42338b3a007400181c303ae391c8a28eb68137018c00e86532282089404d42099bda075c751409b8b3a0e440c18233002a0074031808101f2117410481c303ae026c71b91451d450826705843b1a6d026e0e181d70136082c1048d268137167400e806307260e4444f83b50736228c4508a4501363fec35b8e2e8467005400e806301020e443288edb1c123c1c8a0845d0416089469281e58802227a0c1c3c903b637b2032c0651daa0f247804065879e0f1476d406380ca018c0c181d903c9060e1c8839300ca16542ce80630306197400e80151ffe08cc1e581cd1c8108ce1c881cd1c6d07960c1806507260e447ba8df480c7060c03283930722018c73b41878796362a0c1c06507c20f541c883930212197400e80151ce607340ec8e35200637a2084d2cd07aa0fac1f08ece80f71584293406582121b640328595004e00541c8818700f631ec126864b0c92453c64f8c611942069c09385b50bfa30fc616820b0c1e207c38d818303ae0a4463786b7194501ee0848393072201942ca801503ca192c03d914f034e1adc61c8c6b04660f1c0eb8c5a8467075c62e41e58726) (ReplayFast.packedGroup 6 0x369c15e8da28a471bac28987031e8a133a241c59905ea09cc2cd858f090513fe0378f7089e7414c926831506263dfc380863d075d04fe82184ff104104d609a813f00b1005600a92c089df00548c644ed802a4a9a26fc0150ce9137600a87fa89a700548cb441b802a106a267c0151075129600a8614893b00543004493802a42f2241c01522d1046e00a811a877f005435143b7802a3d8a1d7c01522310e7600a90b0872f00547d54395802a3e8a1c9c0150b5500a600a802887230e2c985432381f2403a18cc0690a064b8c2c784dc85b71194158c535217d082e02083aa8157131c42040a58bce475202ac05507aa13ba01bc00116b100b60008b5f0156082c5e582b117d6029459f8319176a16ec16d8be1078e00dc3d18f93005a2dd41c8839c805b02ac1058bcb05622fac16d8be1014a2cfc0008b5f06322ed42dd83c7006e1e8c7c9802d15fa11fc2918519093e356c191873d16a61274556402d85ce38140168bf485b70ac416d8bea86330ac45f580ab0d7600541058bcb05622fac05585bd0d622fd42ed80a5167e00045af86d70daa147c2918be109aa12b41c9831912161ed42d58fcd0bce2dd40e3806115fa05445a982c5075d0e4e5f082b117d616f4052820b179602ac28c852307aa2bf40208f3120090e4635886bb17ea12b45f043238a3e148c6ad84df0d66135a18cc39d076e2dd402f8d5b16a50ac60008b5f03b62e3a105c00116be0ac45f581c904150ac60528b3f015600045af83190a320c8c29185e50d6e2fcc158829107222ed42528483118217ec3f34391802a2cfc0008b5f17e60a44191831905621b5c36a85190a4616f435d85ab17c2128424088c085b71aec055420b9fb62dd2055cb9f000202ac5af40a580022d7c0528b9f0157075c5c740a5971e00045af81d902ae2bf204fc321062e0aa2032c1950429016600a809f0149008e32586e8803b0d9409d82f313c1005600a820b02fe007200ad08711c2016427e80230a0a0074249850311da23cc48384e1002a0e54227843b1f121a343fe88d3109e444c83880c31161009e06191128047421c4708059004e008a00ad08711c2016400a80238a0a007200ad08711c201641c980150722008c0138397015613f428188e700ca0efc8e1889d0162026416d8d08877f421c47080270156016428183be8877155c36684650a5615cc3fe884f0fb61bdc2c384b6872b421c1ca843a8157421c055839689970d243128f86898f213c83844b581860da47b0449d896a2fd224cc369207d125e2b183c0892b182480a44598e1243120efc80d03be075c0ed81c31c61077e22c81c503bd124e2a9854f126512460ae815109b511f6000822088db36e46e481cd186d116670a81c91cd110ee00e820b8a0a082a032c06511c110d66ee8e0f039e371a1dfc4fd086a0e5c1df8393072210ec386891d12522334499839b02320ed46c0443b87260e4447388ed117e0b6c1cd81191b0110d6470870d12290f6e1348195199d0f060618e00872f0e5c4a2870f120d0e5e386870912010e560be817f10e50c9600083250632088a183c0c31eb50b6e47983b511c10a9e3579154804f05fc013420d876a10f2055c20d0c5a02aa013c0270a06016484388e0804f421c1b6856511da05d48aa8689016618c41b6825711e6154401381291e7a1f844708f5b0e3e0ed405a8442841302dc932415b9c263a6c0e18e5e804f421c22788e0803b007484388fa803b0c1c46380270cfa007416d839106020824115892f124a0cbc29b8465054e138424489110f9e1f64427874b02da0e5449f855702b60dd482790b911b21a241bec365027627820adc393072235ec7588ea702b20f2c6394027803a0c1c46382db072224e4198853d041224bc115892508ca056c01386df108e1f4c24484e1054d08ae341850322d9056e49c83310a7a00741ba86df108e1f4c104892f05b611d4232848904562442013c307118e0dbc1be401d86de056c49c8307118e4a6c446832f05b6009c00e80150046083448b853b238622a44888099213610d20adc307118e0dbc0ad837506fb485416d8393072215941b6915502ea0a9c1808911029e1abc0a983da82b70df41cb8371060e231c16d83930722244402c83c10876056c17b443b85b60f04180839307220f6a1e0c05907260e440ae81591aea35e41e48d7686fb0e5c33389110782016418388c70b2a0e4c00a8391005e05740ac837c886b016427082db0a0613f4492892f0736493a1e0c307118e0d144888059060e231c16d8393072200bc0ae81590b1a35bc139918a872f0a9c18388c705b60e4c10483010d5e244449783b51d6a36548c5814f1f590c1e1838939072e19b41e04397872e0f064928503054d0e5e183828105b616541c98027002a169c1c884750d0e049c1538d931b0e0bbc6bd89110d760f246cc430785020b6c1c98391077e0bbc104892f060e0a9c35c86b51aee35d448883c91af108261c9839709fa158c104430786de4a6c4468281077e0bbc1e0832b05b60c1c0b687410efa10d446c843b0aca0db48aa925902e910ee46c884f09520b6c2ce85a7127e1a9c827868d06ee35c221ac2fb222604ec66280f502bd0e563688027003a005401185651e7e152448b8433013222a2183c0910b4616742ca8027003a00542d38023060e245c04c8433231d))) (q (q (ReplayFast.packedGroup 6 0x1c9e2fd92388a2314e41f785108e3700347b840398d8200e4363471988b6160238bcffd08451c0608b816c8b63140c7bc82fb0d3e18e431e84df0d8113ce2d8867b09e51bd61b1832104f609520b2c3d502c900060009002830f0d1c0c345838322160a0a1c2fb0285186e30d9172848f0974123430986aa3cd2142c339050908e618482388de7155c7da42298b8208a2182c33d21d90a0e18282828dab15548d546c986b23c92351c56522e909961809246815b471c7f9822a802b1a8c34880150d4602b41a0834504ca173c32e80d503011976437816f0dad02b69688627031e062c1108013004202b493085cf04cb22b40bf81d982de22d200ac2610d46062c13286dd24c216942cf8597031a16a4364865d0a06471c46785cb086a06b471986b71b8e076462b801502ae128a364c6a30d92498436a469186921a4236ec0a723811b5647b818d031619744678435035a371c27481d71ca61aec71946c98d4642cc132d2610d92099436a86d782fe222236ad0a502dd1b26131886e8d871b4493b46a3a10e226c33a826110be173c44c41878322062c86c4025802600940c34435831a10d43518e2703923a4a351c1c303b6395a34ac18d031611b40e181d91891061e09381868d270ba413892848d231894968468fa10e0e8c0c0d29d01960604883436b831a063c1b5438786920e1a274c8e909d223722e5c5cb117a0bb445d468b831a062c6678cdf038a33b233ac26d04d2226a1d1c3a301a9198e62681c9191916d617d923c86d70dac2da45e38e12413a154c19103160d14154416f8bc613ec09e908d02dd18ee35986ab055d178e2f190b30b6e0db42ae802122fd178e2f190b302f622522f1c59f0b52178c83e86a68bc7178c173866302f61c2c29e8505065e41f4859863b1106413c42988430dbe199c3604663a16605ec44745e382f6178c83e80d5060205ec331870b0b3e16a435390b3110618ec3468ec88cc742cc44a465d831a064417d91508cb305fc461463b82f621aa30ac54924b9173e0c6818f06d2173a307c5530df515de387870d1285149630785770a4a36922bbc2c50aee3852307ce6f0aee369a207c18d031637742078e708bef06340c5825b035a06546db45e183e23e5a2ebd27b0ba7214c83845d18e9241220adc18d0316056a16cc2d90bc2388c0e38c648b9f030c12745cd9f1e36fa21ac18d031610d22ddc1d11b6d0a9e23682a398b2071c70a428d9c36072474341dd8a6e061c06a859f031a006c0c884e102a64b8c27e85bb03ba230c495890f023211941468935212e454402983b51aed0a360c6866d217e35446b68d7b06ea0aec47b82a311a907760ee908702fe06340c888bd11fa04648a8866d119e0bac6bd41dd82fe13f40c68191070622f4153811922a2233c14681dc8b77061c0a980d50b2e06342d486870d6a1aac17085bb118605fc84b88bc8b7704640eec18d0316355c84b85ca830f07742dd81dd0b9a035408c81868b9b035446185bb060617da2ddc5bb0d6a05a20eec0d50c1e0774461817f117a0c0c30a41dd83ba061e18181870b9a13842718161027a0a9a2e6c18d0316173460f8c21185a07242e745cd831a062c2e68d531aba07542e945cd838e07842eb42a782fe23ba0c3c30311ee05ec444859f0b2e004c00d9005121e0a9c0b0813d1eba24ac2728d85030e30b2153c5a50b3e006c0aa86b325c613f42c691551256190c45a85cd127507762cf85970026006c0c581dd02d2057c9719005121e174484388f7027623541748d75079635da0eec17f02d2057c84384fd031a062c477813b119e0774146c18b0d5e0a9c481868d1ac235f41468d9c8c1f183c08c861581aa230c0bf83831179183e06a83030232230c2fbc17f117917860ec81c318a9175e6b586bb1ad1174e35d8d5e8a330eb424f416f8abe006c010885102ea0da406440d58bee0c0c17d85050b02175c06585bf0b2e0634009818f003616a40c8818b0042116c04080ad0c02146429f85e10d0e05842e9864b044a0d2c193836902de251c69980d5019e2ffa2e9c0cb0b3e16a435e813d0ba61a9a300c505009917de282804d0a0a175c06580130036178404081688be704a47d945d78bae42cc843886e8bc3004c01285e08baf16fc2eb85e3a166223a2f0c53f024d175e85985d6898f131c7ca45d78bae1c2c44a85d38ba63d6a2ebc55f0a0a165c009801b208621d404090050bae020a2edc53f214d0a8e0c681910545175e2cf801b1edd174e00d802122ae03222dfc5050b7d17466148c27183e0f2461786bb0d6a30941468c308b9f1aec61743dd8b9e17446c483dd1b0117461e583d11b05173e6148c27078a30aa2e6c3b50c6e36422e5c2eb05de233a0a1c1431219171e1f790188b7f150c02645bb831a062c0ee45b78aba43e22dac64104a116c634d8695075e4932068c61301a21c14289851d1eae0c5c30340d186260c747ab85170c0d033606680d125ae306c0708cba84ab095424e824e8b5b059463b45ab84aa484426945a7802e003405645a3845616148e3459d8d9614d43c8459986d23eea2cac55508a20ed422141ff83fe18622c6c369018605c22c4c25d1f2910c6299839b081102ae05590b488571b3421584310f22214c37b45878abe1e82263c4c70f3515862b086fe8b07178c33183928aef0afc15d8e248a4b) (ReplayFast.packedGroup 6 0xa8e312865284af319c0e88e2683bb12c42568dac83b309c4837401380261ca20ebc01309e5073e00985b0826b004c09a41918026120a02cc01300b1063e0098d64831b004c276418b8026137a0c3c01309b9060600984d282df004c20d415b8026133a08dc01309490356009849280bb004c08d405380260efa01ac013076d00a600983ae804b004c1ce402180260e4a00dc013005100560ca844f0005004e01280350d22421c0c8801500361d3401088e9002605740ee4013806a1a448438015074623dc00d8013004213a42cb900511d2226c0c8874d117a065446e868f10de06340c58dd11b7e37b40e5839b1bc6017447140218b2e004c33d92f10a064a8200dc03507461a44843801511ee226c012818d0322062c0ab815902961d3445e81950036096c4568fb90b9603542b78de28037062c207856f1ba1005601a83a3004a1a4436c85a50b3e165c2d4818b002a014c207801b02b20dd46e48e670ade061c0ca918e8037014c01a86910322472c1d18015081e056c00d802105de230c38688ca8037006c0098025010200d42d2859f0b2e06340c792f10c46432c22e90050ca60c4c211864301ea093a0adc01b002600940c6818b00a6077c04080350d2206448e583a3002a421c36885a50b3e165c1b5919b0b9600842a492f10c46432c22e8615200a194c18986a9083e14747e740219ade004c01080b102d633b2029c0350d220e8c00a80250322055c0a8815d0e9a060402e8fe700a501762a4862308ba1e3432b40538b4a167c2cb801300360eb432c85cf0c863dbc02e819500a501760c6818b1b6e37446eb8d551b3e372c6e685d908fe0f1c7f8401584ce0052012c0350d22421c1d180251136014e0bf88a4804b06340c5805d23ea00d434890870d1e0644012886f11121c3444a836b23361d34432886b0bee21a2012c18b031a01741d880350d22421c0c8874d00a6192c926802480a7041c009818b031a01741d88597006a014c80286910da216942cf80210162152431190cb08ba107c37386530626147435485cf1f9d017601a869107460054133805d006a1a44843818d0322062c47b874d117a06540b781cb039a073c34a815b188105be0c6818b1866078c0f386951b82056e35d84e918a1017601a868f0d22056c342805d02de005497881d6802b421c44d8015114a0984386889906d622aa0ebd087031a062c13388bd0e9206545fd81cd199905be280908c82b7421c437826710bd017601a80538d22004c01092f1016100d6843818d031600d402e805301aa072c0eb8dc681ab06340c58de7038638ca029c03500a642cc1bb818f031621bc33a80d51e360d143138e1e80a700d4029826704c200540ad865d1169014e0c6818b00ba077c01a859f003623dc0b788cf03b2056c23688ad11ba098c12d81ad10de226c36e88e308aa02cc8aa86491ede1a740298e3e82df00d40b781d9802a09a412d87a510dd05be8cd846c80bb00d402e816f05b2056c00a82690b9e21ba0b7c03504ce0ddc00a415b86d611b202ec03500ba099c130801511721c3c0ec405d806a06340c588ad04c6096c4378015216611b447b856522aa0db492f86b30ade3142029c8dd076a23ba01ac035031a062c02e840f03be056c236919b01660db412b864902de014c151814b1fcd05be2cf801b1eba23dc46e88ef089e485a0adc55f00ba03540c6818b03be063c3a985050afa16042a0816f0c963c6a02ec03502b601747f382d908d9056e0a6803480bb06340c5815723e900d60c6818b006a01740ad846d2336455415481510d620ec2154c18d0316077c35482af0b9637242408d6e82b70354180815a82df16942cb8013004218bc058874911361dec67c415b81aa06340c581df055e0aa435a816f0e32004c01080b10e921a2a02ec05d031606340ef815b05b30c0406a415b806a3f9c236405d806a06340c5805d0d761ad435782af05c2149406a88cf0b72236a02ec035031a062c02e8dd11c3a071c0e28c61086a399a02ec035031a004c00d818b00ba35546b181c7038a308c6b786b10f4e020417d90b30ade235202ec03503160b646cf815b00ba1adc6ec405d82161ac40c5818d1b6e01747a58ddb0bba196c39f415b8316372433882af1bb20a3c0ad42d9806a0b64338848183160abc240829102b703540ad4671831a1aa41708525119e236c3a985b98e1e2352240c18d1c46071473642d9806a06340c584810b721adc16c45b985221e2c180875302b5120601a84358026006c04086b121664554236415b917a232438788c2806b06340c58d731bba10d420791f50d6e1ac435d815b1d3a3a4414884810b72196c338882d0e7205446d4810b00691e9e0c68d631ae20b146a746c386b23ca232ec70f117106060c0836f0d8619720c0c36f0d1e06023d2c5cf11591e3635b86e6804b0094474817f12411e2e18088bc80a70bb4029870f11b51dee47e860d11c5061e49a818711851d4e1d1816e8e9b0c048e5474991360264471446d88da484a39ec52f210242d239bc55f0b6e45fa0c0c16f03011b5e2af845b0afd1b0e34783a30dad15de1b486c288db15dc481870911f90a8e0c6818b08da1a54151472f9fe60124251472d8e1a26ea277c19909dd1a6634c827b05bd1cae29b811909111ca62a3867b249a187430986eb0d7a0c542fc8e030725)) (q (ReplayFast.packedGroup 6 0x25f438583bf12de0ba4138923722b626a2201c3690b3205d40998180877f26cc0e0898b0726020c4da870b0abe0c041c985050382262c2bc89970b464b144d089a907363aa41b88e7a8383425c4d9926120c225bc4a883930abe410c4d4884d03810ebe81a9014872726c4843817f13150aae31b844b20ed086630482ab032608620e0c3a3134103260d090330e5d020e83e897d0a0a02cc2c0816f0c92020c17382e90d8e1a044b740838aca0db403591571f7602cc28285810192003c8aa85e91eba429c2a089a1208626a41c989b31fce19244cb83ab0736042404181c124be05343568301253225ba041c56506da020c92f8ea8872714148b0438f8a8a01641d38f2c871b02d4888419f833e46ba1c5c1ad1c7d0e262e283a886cf17e401442a9880605f40bf836710e2425c8ae8891110a153c1548fe722aa04a41c442a9871a0e3c201853102fa0d9c0bf8871212e2244365915d110a153c3c988590fde1c7c181835f0552225c1df886d0276444c05a85010ada10d492884a686cf100c0bf82a90a620d9c843890507160ebc457438b871e0e34201911f0fba154c0bf858d092e009c09488f1072623421c4c6890b150d9e2018551055214c41c7838b071a3d6c05a80b322aa18c434d84450e3e1fbc1bd836717910aa6201853107120e3c1c6856f0ae205fc2b482a9081a1b3438487950f721f3c84388ff08360c4c82990cb11d62394292816b0809106e201817f210e0aa4206838f071a447c3e286cd0ad215c42b78531221623c420d86f10a0d0aa68cd84030ad20aa2206c40302fe421c48242a9880614c41c5838d06f64554059915702de1a6c31888030bf60d9c20682a90f8a107a206c38907162e845de85c916ce07245ad43679eba0f0c037840c84f71a7c1b3851b04f63f1c7bc863d0c7200a492a802084f709ec89b446f89fa11bc8a7867d060200a435086c08a471b44100914f068e19f428a85130c3a184c291815b0636199437f863d005108ae28183010456471c34185c90d82056c2d186390c363fca25ac013094b187430984098d421a5c01044038806102448c84a50a6e14f449192f1126d1296201857f0b3e421c47c84a5127a0d4c366838f071a1e4c42c86fb096a18dc45b44b5880615fc84388f9094a24f41b4817b2216222c49680270b491026201908711f2167c1c6838f094a24f4366853b0f2a1d040bd888b108215fc3dc87cf081224dc86288a706a61e4c42c86fb0c620ebc25a88b6881314ec2018389071a10222bfc59f0806421c47c84a5127a1b341c4838f071a1c2c49b8597123214ec3ca87410f721f3c204c57f118a453c8e18609114e0264204457f8a76100c2d888a707f610cc2a386670afe248a2d8c53b08060e241c680992092102449185a98c1249322cbc403094a24f484388f90e1624dc2cf86cd071e0e3497885490c46248c10086e70a6e231433387950b2d16961df88d68b3f100c25285591279165e3e7857e894b100c1bd892d1fce04a42b2836d02ee02d42aa838f07160e348aa80b30d1218c425284c081a318e4068458b8a7a1b2c1c7838b071a162a2bfc389071e0464246452b830e05d2080c45d020114961c4838f0a56121a283c38b071a154421e450187160e342a8843e89e7113420244ed830e05c226fc0bf09bd13a6889814509bf02ec00d44dd86d206040b844d3830e3f9a0a2c0bf0289129e2a7841a886b225c82782f910d9107e7ac84448807421c2698403086a0e3c1c5838d11be23c4272841f120a1b342ab855f20fa234434684b70fba129c223857f0a521e42253c435083e241420188f120fa234426988df09ca0e3c1c585570d1a12dc38e8855251a1f8438f838d087e18dc05a8599115d107e21a841f11fe129c22384d3080623c446f84e507160e347f38f5b025202d4887441f89a614d43658435080623c446f84e5083d106e1c7838b0835134e843843522b623aa201c4f909a6156c21a8389071e0e3426e840309be1b348ae88df11ca115c04a84050f7215643ca44df886a45741bd89048807156c269840309be42342c0887b112e45f47c288610132016a26fc43509bd100e21a840309bf423443844038d9a156c26984dd07120e3c1c5838d211a21ec43b844908fe156444882a90fde1f143de843d0806101431b86090c1a02444338f4f10c11376294857c89a7156c2bc44cf9eb6396435144a5a21a1112249c03500360e9c24f4435a16610d2247c71d096d122e32984838ce6017221ac5050e3210d40bd887a88db0eec7b8858f001a0eb221ac46d06f610d2236c483086a14148aa868920f24234245838f07160e34236817b10fe14cc2728555096e2ee43ef448b82f62212241c5050bb610d62af904308690ebe366838f071a0eba21ac55f0a0a10d423fc5430af910d621a850507ee423423f84830e1605ec44b448382f6224223fc38907163b8c77a83ab0752003478a4435886a11fc27290b30abe14142be851502f62214888813d09033f2c26b86a1056511fe859846d82f621da21ac50502f6423443f441f871e0e2c8aa86890aaa106e1548bee881f1c2c83843bf8d9a0e3c1c6855720ae413a1dbc71b075505261398148875f41c42ac90568747150436b439da02610121c9c38f07161a34260436b8916141c2474185830a173216cc1f7244d0aa61c6838f0f21) (ReplayFast.packedGroup 6 0x148c4e3482184f6461c12e81f11042148c1bd8f5b01660fbc52880b50c62155486f8449148d208612e809903ae208453a8f5b0166412405a8631219920862b28f5b1fce0db48aa80b502521a2441048658fee42147e0479b84f61e6c431ca0313823f9c8aa81290d12075c51188630a4627f2431c7f723be41223cdc52304f60cbc43189c7146a0974915879a90c709ec197918710c6273417482610f35218e12e81f10a760264431879d0b122e34142486384ba1d0c0b68b8d050d1b5e79791130a9a1b5a419c1f7106521863b3905902e5217e366846520ae4a3241ec3531e5520ee09e84fd02cd20de3a59046906b3d4c1654833804e20c61b487a6859b0bb4166482d86ee20b2414c8291d2d20b61ba8e6a90530dc4761482580fa006a410c25d051618c4382481f823a048400d481b81322762392c5550e49205e38e84be90230fbc3f787bd0861203e0f8825d221120263068809218917ae23285eb047d20366a090c4901345bc424479b8f363e523fdc55521fd165e29983ef0892165a106c55507de11241064073a0921194039479b8f361d943be83088ff318dc138920e8feb17ec310865684a7094c1dd476d88ca3f042f5c4bb0fc61db2076c0ed244d094e27f82528b5b4b3c08485ac84a717ac7ed82528fe7421439c47e9a0e2282a3f3c1fd00351f7e2b781848f9b0ed452d47b584b6481a17ac3470cfa453c17a827323211bfe1c98a9e8c7b0c74937447381a20fec21985130c5611cc33986ff0c7a00823d9c6411ef240023d8c7c322e216c223ec34503ee11f479c47ad861a0a4a3d5ca27219228823d4c44b04ad0d761ae83170f4f030c906858c8f4b187430980528f271b1416f82dd0bf2467a3c6c78d13ba1c3c4fc478d8e1a1c244ed478b8eea0654149477b83de3e823a9c9490e1a255a06ec0dd131d1d2605e80c100351cfe0818105007602c21d7c60d075d1ce61aa81ad25591cde82e90148e5f02d4155472da18a183404c83ae8def154c10f86f68e5307c4825471386b21b34952426b84d61102377c195042119c6310918083c7114c0f145118d961442169c2d31a6916c6225867088770d242d842d9a3860b620c8c3630321091e196824686130db4184442b8ab210aa1ffc4e3087508de1ff82368b570da42d5413f8a7e04fa36bc0b50d851ace1a486ee8d470d441a98a1e8d3f112c2278a7e8d3b2a243848a868d2b2a6c3848a988d23299c3848a648d1f284c3848a1489eb13d425ac4b52499162619685888ba3009408144f1867209c42e84257843e41c20f1c44b130d00f601f803d013e47ca0e6c1e31ce238cc0e68c7483c7095c0f184f08d1716d48ee42d3a01a37fc16984da851b0a3400141e783ce073472b45e7837642842f3864e8ceb034c7d746718aa2422a146ce49051901ee369807a8ccb144c7f14661864204541cb41c9808200f424f4185830a374470e81c91d1518be92182268b9b173494f81e30c5d197605b86c88cb307dc8fd8081007e476228cc67f0a3118be0e58c4e8b87089c2e182208c372a443848a928bef290c3848a408bd3297c52e839b14b500060fb83451f36088c8d1864f0b4e066400045dd8caa194c2fc80d48b8b1a042fd86c689b307ec01042298752171411444d58aa20fbc225843e8283136426a81411025062e27a928b09ea1a840c545db8bf219248c444c5898a0892240c13d0ac612022bbc1f70aed17663448fca8b9f00d425045cd98da38b40e68e648b97180c04683f484ff09fc2cd8ffa82930bd40a445c98896267a2dcc989131e42d44b341378a2a04da1d2c35306b24ba2047c397011d06760ce8224831711a40c58409074a4bea2d8c6251e85115622a8f8885570d6415545a58b4a1c3c39645a593221c244c7457f84c22592283c09b02fa498427e911122160d3409e837b222e158c0bf897512b226440d685530a0e0b9c180896704e215fc4c78709246e26247eb8689212115fe21983fb0d5a43a2283c4fd02ce058c01e900e8a0314042df8434894f118c80c42d98692189416c84328003000412944738c56056a143c75b06560d440f8828724f5044e330811308e510d68438507094e020c21a908704da09a44eb447b8be21a9a21ad087094e020c13684a70afe169428285b701062a842ac80e501e2160422d8a83151a0fbc54685390b4a07dc2bf86cb22b6166454a833d073610143dc87c10f7a1e543a5884902da411c23d8a3d086a065a2d2c083094e09b41318a0e894f421c25385078a0e2a7a2cfc271246d162e0d690ee894f421c2bf84a70106141c1d18a8d0a7214142af836902ee02d41f7844d22b62a5419e809515060e6c20287c10e661d2c079904702da01dc51e81172585129e283857f0106283c2c58aa10a7a157c28290430af216045418a95151a111c1cd809524f20fbc25387c48b2f0e6c202458b8afe020c2ae90cf151a02541b6915b0e6e021c0078a95151a2a0c1d591b48aff421c280456d8246058a292c2ef059d1406280850782f6020a280c08302fa2a72253c7bb080910d630491a285530aa43f9441f85521c4a20dc2a9106110362fc918885f30d0417c432587da1092054c3690c4e0d140fb91491f36461419280a900ba46a42d543bf84e2423a1c9c7090e1e2a820e0d0e7037201c466a4083872616fc4d981c113160e4c041907d136a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc0f885a883d7421c14585490c4611741b190cb02b61b9c18a83130cce1c448858499245607ac5318a11154a1fe454e41eb8666099c8c381eb0d9a1a8c5018a23144a09c429b8119032a0a4c0018771109e1fec216928c8d471b3419981f10d4609c40ca90e28d471b341998a7514ee14dc08c81950c6e1bbc00141eb866629ec5168ad30a1e09c40f88119032a438c59481eb16a9126617d91e28517421c24c8a97151e1a8c531828b154a1b341ab84f103de07c44188a108517421c5319157016645547ad8fe71422206c3188689016a04a412d828a8d47421c01391131e5e445c8cd8a11016a153454e8aa506b218dc1fe44998666421c0148abd093229c41748271069e0464351873f0d9a1b2410a809b0b1a2b0c094868d0fee1dfc3a187730e2a4a0482346c9869e0ba419981f104ba1c4c3ce82851f291a8e1a79157016645547ad8fe7143a18c434480b5025209744324499a10e00a417d8027222604ec1b2919b143a1a8c05a873f03e2097431b86c90d9a12647aa43f985de0fe20adc5490c461b9c33990cb062618a4068815b23fe008239fd087154a00a4564471183524aa237ad2e1016200d48dc40bd817a4472245c279023e427a10aca11042a28721b1c5490c461174314848b0dcd0c2e1b1924d20a6184c30e86f5062e014c18582548e03206410646ef85361dc43b287fb085e3f022d7cfc51fda03f22c4c71310a5143e51681ad14f5128e83d8856893309bc812448d8352435c213423f84de02d47aa423d80520d2431284cb08e60fec21985150a2614a43338f2f230e08fc11e8a7514462abc31b8481073e2b2a240d28d0f92083211ec6cd230e04641f7823d14061a4c3b887fb073e289211ec637073e15641f786cd065608f4138869310be1dc43bb8ab3088b02e43de81ef1e3e165a11ec3ef14da29dc1cd823c873f13f4186c481222108fe1958a7b15a62adc13882e902320e6c14b87710eee1de43de87bf0b2e1234048850f246508f623287fb1ef5085e3b8877901721c840f78f1f208d07ae00c81b8805307ac10b9157047a14ec01489cd138e27dc23786850d9a27bc4f6905f13c500a604c823f0a760c34180867d229e1d3430e831b064209dc014805d213a0942186c6cd06d2030c04d87a707821564528831703fa144c1f790531eae1cfc5278609088e406a11fc23f0513080428983c0847b085c0f5915724ae0cac14489cd13ee09c4366858d013604a44f7868d0fee1dfc3c0871510aa07bc11e928c851307ac10b915724ae0a241388099061a1b341958267032a0da43bd87a686b7412408c922c8513455c04c830d0d9a0cac92b83690f4e099c0f78288861b0cac1409257061a09c41b487a704ce06540f7831704224a243ac8b5701710cb66ed86b110560ec2186d15714f508fe8ab8a56843309bc186834704321ba211ec6310931085e01381eb847e07ac51689c10d9a085c29d8099042a27f48a7846f0d0a18245128a230b12286a10aca0313820cb413882e9042a13d4511904902321e2c3a24215938228b43668a250aae01cc511924d0cf618241f782670a06270404c853b140606548618215022e1d8425187992435085e10b82f513f9085e36689c1061e288c79791170a9a01cc51241eb888a07ac10b89cd138e0d1c180905313da278c962839b05da0e7a10bc44503d60cbc29d823f047a1b341a8825d03e202642d78301229e182410b8f170ec209bc390870106b516be11f823d0b5e097429d83510e221bbc528471183e21b3488880b507de156431b86c91f821a2443046ef8c6e1b3e39c8f23251919be1f7863710bd16be04c853b0d9a28d41a3914f08de414c3048a7714ea29b42c4c55708ca2042252c7650e7108f64fb8a57068e02648a790530c122b4c55b91030ec21e642cb41eb888a08fc0f58261047727dc4e682e904e208ec11e89ed09ea0a1c4f7423d939a0ba41388119047a1dc43498667050e27bc27e910b027a0c4c37586e9094a04da143c637241d08f60d687650efa423c378868d047a0e344f7428584e21b343ab878f0de21e04847423b85d20cac26341eb865611141a8823f04ba07c429d809903d61b3414382850f3a16241448271035a08ea144c0990a760a040ca82110eb21d8405c8721209205b453a8289249a19ec86b8dd88b5318dc37941eb813207c412e832b06a21b6453d827105d21bbc388885d104e07ac2788f170b522b4a0f5c09903e21b3c0d6819504221d743b087550eea1c840f5926d209216bc33746ef83e2097419585890f3a1d6c37747a5806a058211dc1f104ba0d443b3877f04761bc49584445847e11143d282f5138d1e961a8825d03e21e9436682f5061e293c79791172226153452880b508ca18dc40391528f4b295c3cdc27305e62082222c3510f3627dc7979117222615344f780b50c6e0ff418789ec87fb0fbc366853b023211943fd87910e821f3c42987c5208e1bf4220844507fa12b4243479b8a760d4412e81f101321e6c36682870ece1e92410c36523c51e9688980b521ed0a1e12e832f0e860a1c0b6479b84ba07c404c832f061e2b4c82487470ebe1bba187c2fb249a1e94918423f84f6218c3cd827b230e20844e6837b1eb63f9c8aa80b313de02d409486890c620fbc2aa81d713da1194433853b0fee1dfc3c187910ed60c3c1bb823e90cf) (ReplayFast.packedGroup 6 0x2c6827868d10aa1c7417240399fce04cc2b2836d00d63d6c3698f8d0606425c7c2818d0b96152c8f04007807202c4003817f0ee63f9c7ad8129016a0dec059908722aa18c451e8a390d12153c2d88a370f8e139c1da88168163421c0588039000e05fc52185f70aa608644e2871709960fec51c8531147614542898f2f0c6e0fbc518885f073e28f210cc00702fe290c05885f7046628e410c8a3d0c6e0fbc51b820d09021f14518830f1476119488f4219800e05fc88880b50c6e16c481d82188467432c31b83150626442c24c8a3d0d9e28c2058c039000e05fc0588717210e290c51c85510a5a0b02058d0870465005e00b800d00fa02fc0584233800e05fc521823313890b061498a3d20e218dc1f7844b10a6215c88f82570e3e12aa149c72f222108ce003817f067207c41ac85530d9a18dc37d88530e2a09bc1198a3104870d9424c423386b2154c31b82930df5086688b8739146100e60be800702fe421c4b34023876a3ba2003c007060245640b788030bf617147f3815318a5001e0bf803920c208643ad8aa10a6244543cd826515361194271800713ba08f48e18a93154e0fbc36587f10ff61f4c3dc8a890736165c0b58486800f2a841328a9b09c611942989115060208cc55383470cfa47248a78201152618240038a890d3e02641f783b507360b0480c8023174e2e846f586be84670ce455082651536119429891150d9608cc223845d152602641f7860d203108ce1328a9b1512113c36581f11542138c2328a6706aa44545448243076a482c39c8769091e1d9c3b487150e3a08ca160c2430d7e3f8432a424395422a241da8a670bf20eec0dd838a84670b0c25c42198a621d6c88a879b043208cc3848265048608f48e1861b0d2a19bc53242438d9a14c431b82432392453c30482c114be272452e8a5b08ca026440842c185822a2c2408a8085834a3442a871d10be41441f78a7e848718dc38483590d9a14c434a878d14ca488c23284e310be07c4346928d10a6215442b87150e3a1dac79e84b7058210e4121423384321d6c88a879b04ca10ac11e863720e2214c42a88570e3a1c7c217868d14be29742328232885f14c41728a8b08960fbc3bb86f6885714c43cd863720e2214c42c87d70856297c4e4846509c607c488f8573085e096c361442ba0e2215c3b588550e3a18dc34682e50e722752172c53108ca138c17283fe84330d64366875b060210ac3848265153e2a5433e91c92386453c54689d70c122a0c04c83ef067207c410c8430885741c442c87d710ae1dac42988430c6e14c43ad91150f36099454a842b047a470c5468a9f08960fbc6e7857308f2447a215ca610e72275a172c42b096d00e6830817f05ca05fc01c42198f721f0405c8763043100e601c85a5238605222d2c8190a0205f42d2863723920bd44c389750902261240cc46f029305f42d24039829214040be907110b21f5c01c4807889e139c2b940398602201c4c485030d0600e44c248078aa614c427185730f17113c95f41498a0e05240be878a8ff3138c3c7c4e715011e2e4a489750c6e0a4c83845c78132112c2e3477b87de1dde88f84ab895610f2313c34b01150e3e05f80bb235a00d41c784de814f029c31392c90db9067e1b68565033d0996056834504c9067e7ad8fe700d602ec40f818702de0c040cf477388ba05bc2fd861f0cad08f605383450c4e08f23b0c1f91ec91d7623884de8eb713f402b812100ae04f403f81608eaf00ec7de46c18d1a413c81c8f3c86fb0984176883c83370d14180836504e60df40cd91b100a509de386870f14b1099618085030d06099484486c10d8e09dc917471788ba029c31387170db9022e369836d016645547ad808b1fcd02c608280fd08ba02c239fc53d0d960ccc04c873f218a210442580b90e424342214c27106aa49ec21443b984e20d541dc44938a8a124a1aec35f204e0d7209ac1350916016239fc60d01323f0c862471189ee451a377c45d25551b260d192670d47435c811864e8cc33f14246463da16a19b408c8f46847302d411c45a98ebe431a291d21913e9022e04592688097012c1d6429793de13944f641eb814645da014c0290c5a00a41a481eb20c218f41c041eb8052470c0f5423d844a089c0cc831d03f2061c0ba81710a3602fc40f866083d700a40f582d907f61454291823d1422298c5478a850c6e12041cf8a9c847b148c01483fb0a2a0b640f5823d149627f451a8a470c6e12041cf8a50847b00a416c81eb0a460e942198667099618943668349065608f45388abd05d209c408c8217052d148e014823b854a0fea10ac2710dfa3ec484741eb805211cc0f59097154907ae014862d03d5015e888805709bd07ae1b7802923860b642398a57047a2b22014c1eb239208540f582010a260d1c82982f508de418411d8357078215640148abd15862aa48318a1c805300a454e8a85142210b631b84808477298c0148a70842b07ac2918ac920c200a455241eba10e07ac4e389d9042a0d8c865815b13820c541898261093208ea10ad08703d6276401489e683d707ac10a83632196056c4fe83150626295c31b910b093229443678a3485273c8c39c4215a10e28fc0148a4a83d7421c19981eb20a613d40eb92f1061e0c4c18b873f0f4e08540f88293047a2a742d48a6285272b0c2d48a708517)) (q (ReplayFast.packedGroup 6 0xd5439f408b800e0cd47f381291eb602d42b286d305fe27545068a5f013207c413883550e7e2a64068808b016645541fa86310d12436c2d885270f8a1f1c372874324f61e040b68bf1051e0b2a14ec56700722a2a149c1011fce3d6c05d818700fe02d4183837b015614c42b3817f05260a7401c829f800e275c82487b10e810a7601c8a8c85270c1c7f38f5b0176061c03f8129016a0dec2a781b723363f9c2b38039000e0464271812914ba274c505827106aa45543448f3d0fba49ec59e814f17bd06de271844b07de15cc3fe87c30fb611048dd8f3c820302ac17f810102fe0a4c14f82d522ba2aec52689eb053a13840db8a2106b207c439f8324853b457414e8325a12e2b3216aca8b152a444404d80b50556283214fca9b22ba2b3a149c17f020202ac298829305aa421c3c7854f0896095c2b98a0d0ffa009c427829e85ab421c5454293a10e2a6a080c0ab0a6205fc8438100836f16942c680c3026603f476082d4820304040db86cd0aa60cfc1499113222e02d454682ab141d0a4e17f824d064a0fcc4eb829313790fce1d2855320921d043a5884f0df2183c34485530d9a20748a9846302e50c9652e89d3064a282a19fc2ff049a026c54689d70132412422583ef0e821d1c3a187950f7a1ffc37184770ae50936003809b147906de08082ff15262a844ee8a43222e4444885809b2092299c05a834d142a1d043b282c28203040412682ff036e1b34271854f067e0fcc12b836506b2093417f81b70d9a41c4225885313a649ec137849887e7138c2a782570a9e112c0588a5c867f282c03989bc849b0bfc0db86cd0a9e163401381290d82297403989c8836f153c0038027016228c2080c54f05fe2a4c4ee8a4320921d0c3ff8455151102ae29880ab02fa05fc0db80ab02fa04041bd80830a9e3f9c099812923363d6c2b282ff09c6119412690f9000e034c8aa8119024e1a241588b3d09760cfc4c089630fba0ee6138835524f504060bf817d015604041cc898922ba020c2738994873305fc0be82ff09c6020c88b915d013625d41cf894912ce2564192c7130ba504060bf817d015604040dbd087131104060558101210e05fc0be82ff073e16e44a489672446263c366884102320ac42328501222e026c4ba83a50e522562080c17f02fa0bfc2a483430c460e7c4a48967036e2564838855310a6040438984651bca445c28041b78aa615241b4809b010602c46f29113027606da126c36d1fce1594369854922ae18541f9865e83ff425c21a41b78956111c1ff868905f61a6417082df101606dc18a81ff004219e48df42438276059c8f1807f04f213a2080c11910a621643a187d1223e1f5c823848707da15cc0488399088e1082055d0870ee604041928007066a05fc12180ab049a27542f08a9a849b445c0bf8119077241c42f08853049a114a2f0c1f10c6e096c36b43b9954e2a8416dc4e305b502ae0bf800701562a6c33285d28157001c19a817f077202ac003907110a6210c38990b514c90ee65538a6713ba1b2c85a835504e21782121c0071426283485a88470eea046433689bd032a18f414c82eb04de090c4ff40ab8156114a192c10102fe056c22e8623064a3cbc0a28654864b188c22e8551000e152434a83b90cde0c944e489d701622752192d07110a61d0c3898a610cca411c2328091064a447a1dcca9b14ce0bfc4ee81f102320cd437782eb032a2d741dc46958aa228544ff8a0d0162283c337d10b0626432a332c9d50e26297a32ad0af00b2187e13c82428863096c0ca8dd085ff14c417f41018b4a163406181390266016408042ff85fe0a0400383690b1a030c0998139004e16b41b4858d0b4a030c18080270861165e0bf89d088a705fc4ed42ff8502001c056915705fe0a0400383692216140422984e302fa1952229c2ff0502001c1b4910b0b2e0e7c2808301043e171c223904f0d1a215438e85f108a63cf4094817102ea12ac062851b0a26147430f92b5018e207c26e815f1f3a00ec210445388a619560bf89888be305fc0f1421f8a9e087c2e344b987ea4672255c175095612e22e3c17f1bc90e7e0be817f13210d9e0be894e867f05f44aa40c18e620e7c06080592176006a17fc33f05020bfc7d48006868f0d1c33e86eb0a2a1ba435f919306cd164e80485931ff516b609084388863483418b84308b4b163409c8133004e030c1b4807f087110c6906843101f9086606280c70431165e139813b003a0bcc8fc8f2f2226146c062881f02c6057c08a84dd007e18ea0b2c6950e1e05922c9c5f109b506f634e870f0e1a2ae20b2c70d15a9042696785ad021205940de452d9ed620ba25cc17102ea3ef485744aba15e011c332448f8d6a0aba23cc369241a05c20f3cca903ce4a3c74944398fce1cd2218c3211d2910be0fe8f648857164c2c786a6873f0414081807d00b10e2e6cd802085eb01fc41242e58aa6113c12b42c383e2096c86940a788ba029a160c9c3219226fa119c9590e1a259210cc81f02d106368e182f4800f05fc003818d0432421c3ad8a0f0a62153c0cf8a150d9a08cc3848265142628348e491c3229e119450589bd0c12171a119c79b13fe1d6c5078531033e2854119854f209e21643eb8573089e282210fc21f209d08ce3ad8a0f09ce28220c6c17f000e063410cd08713f50636830817d12b1) (ReplayFast.packedGroup 6 0xa4e38b86ee84af009c3cd4255800e27f211cc281000d02860508760843f0d2493742119066001a0ffc1a9205240cc00541cf81f2475a0dbc11905b5062e3d68210826b0d3c977410f8a8e140c33d924d0942182425340d18a8e140c009924d0cf60c2c27a842b20a60c4c18b825508d640b2011c44f0045022e0878126809f013c04580d10a060c0c0c540d181a2013c0ff82ff069604d404581cf24ea06dc8aa41ff809e075c04541cf9eb6013a0dbc36d0da6073c7db80b283171c9c0b74135a2ae013e068804f026a45740ff413582fa04d406885f1026a022c02780d10a02158c09e8fd90d1213dc23484d70766062c2a99111016a442c04d834d0df2215c38f84430c6e13544ae418b82fa062a09ac08b009e034409a81b68317013c068808322ba0e7a09ac13d0a8a11a42b1818b07e2200206ec27105d217ca027d087009e03440be8134809f421c0be80d1009e022c1cf817f130e026410f898f075e037210fd24d0c120c3c2e38737209d06c60be817f12cd013e0be804e826b05fc4a4404fa10e0cfc068839f009e03443c5404f81a214c42a7808b02fe263c09a8dcf0cce013c95f84e7043e04ec24584dd04ae256209ac54f01a2212c3eb857309ce4afa008c17502e2146c06380c5006a124c0b08011010104b631b895880d7137408f8162809f048c1d3800a80733f9c7ad80bb030e01fc1b6856500d600d409981f30a0600e4249854500b20e9c290804e81a303447f38f5b0176061c03f808b03e60bfc2b3812d007300e40eb8626825b1dcc068c13501a204b40458503020205fc0d8872d210e27220d8d08714b9034604581f3025a04d414981b1000e034411c908707e908e61ab800702fe0a7439f81f104710a768438a8c81a327cc56280d114510a4e84381b1000e04d4149904f10a6210c0bf827106ae0b04862812d10ae1c7c29789bd0a9e0a72160c1350d96001c096908713a649ec50542938362001c0bf8135025a421c4ee8a9301a228520f9c4f7064904d604585030526040409a817f210e299427a8a60826b022c2818101052604d44e790c902fe272209ac12d052607cc2a7808b0a0604040bf8135058202641b38359210e2994009924d0d12182439b86f886cf281486489fe8583297484b8a728203009c08041f38526022c28181f3045a040453e90c908410a4e045850305820a4c0bf83f3219212d44eb429385820d9c2a9838f06ae022c281817f03620ffc38988530df21a2491a850300260a4a1ffc475083e457488583ff1425107e3d58a0e87ff0c4c829438f81160bfc003849714a643240bf8a3c86cf022c160817f210e2a8427a8aa6858304b42a782c106ce413c42988570e3e0e3c298817f083e274c14ec29d0c6e0ffa20fc5310a9e0d7c7a489e90c6e1ea41ffc44b0773153c3bd438f86ce413c42986cd058208b41dc800686cf022c1b389f9219205fc4ee436781160b04116800704e20d54096833303e214c4843817f15262a9c04c867b249a182480a87b90f8202e43a58763209a2fc2160c1b1011611d41b382c102fe26f21b3c1f3036204b482788530f76022c0bf90871416284c04c8243892a49320f9c08b0a0607cc1218a0702030bec0804243811604b409ac369078216340618027026907ce04581b1145e43241c741b1856a04b404583690782163406181358b4a003e28d8513027204cc28180fd0dea003c21c412d85fe022c09a8503025a0c940d8908702fe29820d8c1b105fe022c16a8007026a0d9c365812d0a060c940f9908704860fd60bf89d6848709c41ac85d683e705fc12141b18116140c192812d05fe0b54843817f141d04b617f808b026a0d9c29782d5000e0fd41ff9087025a0b940bf8a5a825b0d6419b852f0d960fdc138868d209e214c42a88430f021b8436f866b0cd21154096871503e6184440a841f03620bac16444558b12413a229c2eb241d0ffe1fa808b05fe0b5409a8367210e0ffc0bf89fe87ff14bc82788590fae05fc2a7880714110fd604582ff026a0d9c16a800707ea421c1ff842182fe299a1ffc54f0a5e1b2c138835502fe277493d87ff100e2a221fac2ff01160b54843838f82fe285209ac5451e5e444c0a2813b0a3a02ec09a848b0cc2006c01a807f24e50b562a283c10b1a169439882d50a3a04e40998187029e01641d3804f891a013a1b3c08b0a060b54003833f06ce421c22e838f02fe2a9c54f8399873229921c7d10b22220c6c1c743f393e245744ed43998516276a1b3c50305aa421c0bf8a12867f4bc4045432588d20c32172c4e705c90b561e0858d0e62146c09c813309250a764ee87a913a50a4e8438a9e8487421c5504239a10e283a0f1c765047106de0ff850082030d9412140ab80fe137a045c0ab011604048cd81b706ce078c003817d02fe267c4bd895f131207c41aa90970e7e26b20dbc1011fce04a47ad80b506f6022c055853103c6001c0be817f0232020c2a784e308ca0ac41499097036e2692149c54f036e261a0f1d1570203022c0808367015605f44cf8099135e14c42e483ef03c626b422c860d205d078e080808b02fa05fc84b89888203022c0558531210e0e640bf817d05fe0e7c4a48967130e154c82487430ffe078c2b9408b815614c408083071eb63f9c1bd80bb030e01fc149817f053a3f9c099919b0ace00e404540d183e2))) (q (q (ReplayFast.packedGroup 6 0xbac2d887c50f8e447c3c084630bb20b22055c56f0861008e0c782390046442c18f80aa804700e411c83af00721e340c785b50c3602641d2823900460e3c3b383330d1e444405a830b053a29920c7c239031e1174149871702fe003c51e89d7032a000c2278a82831f05fc0078a0f00722a841ac86cd047228f4546818f0ade15c40c98349086618941fd84cb0cce144c54a8a83066a3cbc08c839b14c20dac13887cf088a1f520c9c9d7141e2a841ac86cd047228f488a881d07de064c1879113152a02d41359048832708e451e89d70666283c0f88a6104e2026427880b9152a1ee4121418f87261bfc3868ada8073455c00782390ace0dec0ce87731eb600e405a817f151a0a7c54a415b84b606540f886cb06aa09c417582130db6438a07fc27105d60d3484740e99a2e05ac6c540c984e20bac1ad400fa10e003a009c25b035a36da007c00f002601be1408289000d004e0bf8012802b3dc4810806f02e1004e00a8503001e151c1fd84a902b60c3c00992f1249a19ec816846b08f60324309851b0c3a1b44290818f0bf21f7a00ac00f01d2152431186e70c5a11741b18629034614c42a787f9002a11943338571000e046439587cf0fb21d2c82380910846109424d83ed16661e5200aca3b13aa005454040e981fe1fe4007815b01d218ac219862507f6084410f86670ce6144c19a81ef03f600842fc864f0c6217b40de846502321cac3ec874b0e46411c0488325044a03e40c9829b05ce314a0deca9b0de63cbc52f40e98ff214c4007815b037a07b4132815b001e1fe40de81ed08ca14c4254833901d20c4451c83b50232065411a80c30b4a163412985af01fa04cc7608d58846b1b3450581f106b2096c145863714ba0bec889823f104106f62548a9b147627545458a81066a0ed404c8195037a2834061802704a60f0423c85af14be37d4289831705d61fb46ef41bd8c6e1c043da40ff801e056c0de815b0ae21fe429880ff03da08d4132c9d30622277211ac465095203a41888a390232065400181a91fda40a40d0871b07b903a65218a9302320e6c074904883db153c53f8597146e2a24366807281ff12a451d89d515162a041da8099032a000c7e28fed034603fc68a858f105d06f616c82a2804709dc2fb400f82fe056c007845d075e0a0400380c30b4a0412007c15b0c3614c42a784a90ae2003c140830104ca084400381650f1a0fbc2328099037a094c96283b507362e841ce400f8ade056c30d85f70772140c080802306d2030c41985a50782003c2c6402382b6140c08085f70732008c0de836702b606f41da850302020e9419a856f0a6212a4365870914ce285413882350e821dc43dc81ed02da02441fa8d8b1cfe048c08f84df1a9203f4118917b1c8107b6138856f02d6405430486db05d606b42f3829519ca38740c980fb18a1008e28184a903da211401181bc8733056c28181010bee1e3404c833506162a9c1cc8a1286170e9436587090c1a299c50a901504e207c418543b982b6059408c84650c3614c42a783ef037a0ee41888aa682b705fc0ad434d8f061e1438f87e32405056e1f881d702b615c48aa80b31eb63f9c3448631016a04a41a643f1a2ae0fc21fac8451ee201bc07e4235876a1f0c05c820d046a13521f9ce7f187a38721f8c007033a0a0431343b98d9619b47f543af8bee0e9e38b878d08ba0a4c0ca857100050e3e1c78aa714261c4c532438f8d961c2450a92a514cd0d9e5538a13085a29921a6c54f069a1f8438f85b108860ed453f434d8ff2153c25f8f3d076a2a0219fc50d08790c4623283ef0a9e1b343c887c50fba1194271820d076a1bc4957430b8f320c4217fc7f502dd0bde838885b0f3e0bda160d08703110a8e1a491c30c4a0a8c219862b0cae3f7c91385f909b10aae29085170a324b52117c637058106260278833031107b6281834c815713f41869111067e11c40554189809e067411c804f0e2e0aac17f817f009e08441d3807700fe062427e836683131a7c19a83a50aa214c4185857307724b9419a83a50aa21b341c7885310aa215c42d87550e3e0ebc1f783a509ce06245078a61103a06b413882eb087a1e5c1e9822f03d90e9e016804f04220e9419f83a6874b0e9450a835514cd0e9e34f83350aa214c4185857307724b942a883a7071d0ee653f84e715190e9e42b871f10a60e9c1d7ca09150618dc1dc43a787de215c38f88530f76062427380b5103a03f421e8091078e1b8a185c7fd100a213c3e183a706150cfe27e830d221644442b181f3067e1454290847106260c7405f808b004a4a0a1d3c38f142a2a9c5338a8915421b2c1388189041a08d43cb438f8aa2183c37c881d20e21a344ff4367861a1d74888434d820a041c05d80bf0146061c3d242ff8556013c1fd851305fe013c21986730c4a18ac10f85e703f600842fc81e685ff01fc10f831d03f214aa155c34d02fe1544027869f0202444c2708503016a0bfc155873d04210d3611d804e867f04f40b0432581fa089403f81a686171fa4549418989aa06242d842ab953628341558a8a85ff2a9c50982ab15210bde1958261216d0b6e36e823d052506760b78f5b1fce02fc05d86210266061c012819c8453168c11442c385ee0dc401742c184e2114a011c4e7004503b619080ec83b314d40ec4135865604d214ec3550585) (ReplayFast.packedGroup 6 0x47e8898027016a203c12a40c9800e021485980290192295456e800700522b5c56884650d9a14ec2ab83ef00e61fbc4fa871f106628ac31b820d15690326003853906621b2c859808507ee006c91580c9042629ec56c8ad304e20842064c0070e1608cc0648acb0b3e29da064c0070e160d4c0648119109a0b3c0ec811f04c220cc50140c9800e1c2c53a82f7101a288c41989ec8037051488982fb0276009c080882101760c541908279003613fc03f815f1be601247608221036e0b0c3579127019108ce00385590e160cc45288213149e0fbc013846504aa16742e941f5800e00a452a871705260fe44fa4085800e021428190b3005207d452a8ad715ba2b1c38b845d13ea2ad414983f904ce065417d8dd1000629e41f2868d1ba61ac46ed41f5800e021428190b3020248ac00381f514ae2b2453d82db05260b544fb8017145a06540dc801283eb001c198870b046607d456182f705b60b5451241f5800e0bdc0fa82db05aa2704501823584ce20f20fac00703ea2872119c00714a2292c51a82db05aa0df412a4085800e0fdc28190b3005204040428a5515ba063c53c8271000e00a4281810114f22b5c0fa82871455021600386cb2166140c08092570a760cbc1fb922b042607d40428a2d0a1e2b6453d855507de098411987b9000e0fbc56c850f156e0ed422483f3046a08e461e83f5188e02441f084048473317470c83e120d6179a11ac84522f63862119c2710efa1e5401c84b3058d0216003870b0ab2021417b8a24810b140c080870b05ee02120fac36901860f042d288330f4e03f428d851303fa1bd2042c0070d9622cc5018a1b07de2034138904f01620ed4240844910a6215c334866b0c6a18cc38a871f055210fc04281f48427001c52b8a51146a1c2c406837d138e20cc12a40c18b1a04cc060421187de1fec3b88304841f001c29141fb800e27645518a8f22ce28420f6c00713b2065451f41b18362001c12f41e5800e49fa0dec00713b209a44c641b7800e2a144f183f9148d06c6003898d12a609744b041a9800e47dc5088a630b162a920c7c00705ad00560038971002a26da0c4c70b209d05fe0f28a7e82fb17a452f87cd14b61394766412395222a645438123076a0e6c76641498abe100a091ca8709ca2a6208fc007066e27344f689f70cda14d4058410f800e155c54b8465150a0ed427285950de212da058cd410dbd01be003898d1372268c4a9870b1011013e0f8865c802b42d44d5400f800e06544e6400782fe421c007804f00de05f416085070106153c00a839f000e06c40cd80a90b8e02c42d18988800f01bc00782c1002a0e7c027817d0a0e020c00381b7131201ac28185c706ae178c346827110a6215442187811b9e199c07f812905d60b2a037d08702fa003c160804f0a0e020c2988015073e256417292be800f003c027806f000e4254007804f02fa0b0416c898e80df421c0be800f0582013c28380830a6200544c7839f00de26241fd84330232119427185130cce122479787cf182a171a07fc36902e205d406280c70a36144c2e7406b8a0601aa068c1f7068a11f4277822080d70bec09d856d00d5032609d8f2680df132c4c74015a2ae001c0bf800f002a06240b7804f23363d6c0598f6708e60324310837b22ae14046f2817d036e26240378958819305fc0be898e80df140c33f81ad130a396c2738e50802b003c8be804e801f05f4064806f210e003c00a91c90d0a0344237850102fe421c00785311322261c18889848193421c037800f029100568438015001e259c386897280df00548ab8006802b05f400a806f001e06a41cf86cd031e15ac2b78753066a141c16c8349086618941fd84cb0a0203fc333851301a23cbc08c8465019212243e787d924e21d2c0f78f1f02d900560be800f002a080c057806f03520e7c38686cd031e15c42b4856b0ade261c04c81bd013614041f78073131249348298503021e0c5c6918123023e191c2d541bd80de003c0d4839f0e1a00544c38099001e005410180af035201bc1408947032a1b2466741a9a12e063a00ac18f00de003c1a1862d073e1c3400a817d129100560be818f00de0d0c978800f0c461bb4189910b0a020e7c366862d0c2a199c19485490ad215ac2b7828101a2046423284890f9e1f643ca874b07da05b4048842703524afc24d8015076a35641078d8e831f01bc00790870291059613f83268283024c1ed40ff801e08ca068c00f13121c344d740c9801e260c386897480df421c03740ab8fe600e2037c00f02fe455c8aa80b306da1a24318856f0ae23f9c7ad919b221604a405a85011bca153c0be80ff12b100e617583be8047172c293400fa10e05fc00780ab004600e4237824c807301bc51e4023804600e400784970dfd02ae01184970046009c007802301560d8c54682d913ae0264199803915421b34298911514c2032422583ef152a043c091811f0e920342055c0ab00720a041d340ab8072186c011800f0dfe445c3488335015620cc3c640ab819207cc0b2402382fe063c27e8239004602ac219862507f618ac33985150a26087c0fd8021081217e40a0864e8157063c011866f0072063c2da802309ea0e9427e8239000e442c1899289015626f450589ff141a064e19980c9832a0322055d111016a02ac4ee89c913a618dc13883ef035a)) (q (ReplayFast.packedGroup 6 0xb0413883dd012a07ec15a833d0d960c2c210803904f243e41b4809b04d605d40bb832506ae0fbc2268129026602d416581810efe1e0c01587bb0e2a1e4438f90c1036a17fc23386d5088210fc30583a107221e8a01cc3dd03f60ad411680390f061c7c0d491710411037e183854b06c60ad4294851507ba0684192846501be0b9c18082c104e2046433683050ef21efc21840df87ba145415a81a10a26037c1ee8279016e0c9415a81ad05ae0ed403c80e701d2439c96c40e9989a13fc60940e7a2f60f7413c80b7064a0b5c4228451076a38fc69d80d30645037e1ee851503420c94289836902ea05dc099818101be052c0a9803b05ae211427283b501d1037e289836902ee05d43d085150342039c06f82010496173422882d681bf0c940ff82d71ee2037c0b584e5076a30a40a78c8a84030c9432687eb05ae11441da8079191107fe192841905ae3dc41da80791805039e20e841701cd06861bd84fd03423f2a0fdc5550ab20c941bd826a836b0fbc27941a18136064634481a883173dac7b7410f85aa4314164409783423f1401f81068017047c0bd82030196002c04b81ed037a14ec02f811906c607fc0658097040607b40de83f7015e333a02fc333031605b2005c09707ee080c06582e700be108405781910666043c0f681bd0a76002c0da816d19821d1c3af9209060e0c3c1b18df305ae0e6c66841b5812e0a3c08c8cdb06c619ec18385a92411002e7f9902920663fb4811800b087204641b1410f80be043a0c8c05f023d04ae12a82ef04f1043e177811e80bf05ec1fb820300be026c23781fa80bf032c10181bd07ee02bc140809705ce043c15a813b22261e6c139819105e206d441780c50f1233c440f8cc90e76017c0958cc2821f032c10180ad06c60c94232853307ee02bc04b8145092a032c0a281bd015e0b9c017912d0b42043c8ab81fa821f0c9413586a7021d00be05682010cfa0d1c309861d0e9a144c2c1831b02ea0ea416b86c702a60f0c01744958196080c0de8097092a09e40d685e719bd125604b915704d60fbc2ac844d0d9a4064306914f060d123604980990781122e10180932271121e68b8ef108023b32240c6450c5d0d4e1a9827906b209aa1a9c35306a2090a23ec095151511ee20183dd04c20fd223bc2e5050e46641d3446b841e0a4a0f0c969132a42d44cd41d58e1608e20e3c1d51c86071c6fb41d583c207546dd42f58a2a15ea047c07d00fe03ec07c808f05e91166416882888ab04a492d445381f23d6a106c68d0419113e7ad80bb09a60dec0908026889717042624445853600a414f444388be252221cccc7198a07a45fc418b8e8e1d143af87750315043e3468cfc819f0be431683070a7a0c94160833508ea046421c87cf0fb21f4c3ed874b108e05b485a80cf0f86043a21cc32508ca0b0431683070cda10c624484e505ad028e05192b8885b09e40d6839e884f09dc1cd834c884b140c1b142978ac20eea003c007052d108e003850e8053001c0144055800e0152210c0072455107e00392568807001c8fb43ff800e46f21fec00714ed0fee003897e87eb001c4b043f3800e27021f8c00714550fb60038ac687bb001c4c643c1800e268a1dfc00709d50ee60038a02875f001c51a43a7800e29c21d2c00714d90e7e0038a628733001c53c4393800e29ea1c7c007155d0dae00389aa86cf001c53a4363800e2a5a1adc00714450d360038ad0867f001c569432d800e27ba194c00715650c960038a9c8623001c56b430b800e23d2183c00715450b960038a8e85af001c54242d5800e271a164c00714950b1e00389708587001c52842c1800e28fa154c00714a90a8e0038a56853f001c4a9429d800e273214dc00713e90a5600389e68527001c4ec428b800e27b2144c007136d0a1e0038a1c84ff001c5124279800e284213bc007156909ae0038aa484cb001c564425f800e2b72126c0071371090e0038a2c847f001c4fb4239800e2ada119c007133108be0038a468443001c50d4213800e278a108c5a7228108362aa86fd10aa215c38e871f067e12da0fac00721662a8a0dbc007131a25fc1748970829b0c4c7fb4145800e05ec531411f800e4a5a060c31d03f213b205ec0072529029e003817b154901662818018804f001c00d8a9d000e009c5318029154628fc053830710660da42c680c307821694552801713b204cc07e851b0a262a1402c8a8f109a120454b86310a0602f437a40a7800e2844003802714c600a451f80c1045e2a92013c007147e444c8cd8f2f004e02d4552854d142218dc1ac81010a062a5c1fe8a8f000e04042818a3f066a029c0038027142227640f8919b154a0d6431b9113016a0d940148aa30d96126412d927c8193097486e401b800e006c859802901830674313401b800e42cc01480850192006c52a8ad715ba2b1c5688119000e00a452a871713ea005c0fa829304ce065417d8d5514f2055c346832c8037032404280072166047c00d8ad915922b4c38b81190cda27dc14983f904ce06546ec8d550d5a1ae40a692a28037001c859870b0182046433690b5108e212c3ba87210d26411c048801b08ba041c081807f0b4a137c30f82f71405006e00390b3003629c2060c007157a0bdc22e80c11445047e00383312166295c5288a4b0e16156438b89c704ce047c51a922b1079) (ReplayFast.packedGroup 6 0x48dc1b5806f07ea41c442d879f08f604d2037c70b0a7a0cbc1b4806f0cce02c40ad406f8a061c2c04d80dd01fd01ae01c801500ce09341ee80090e1614f419783fb068a0c04035836903ee4524054809b230a01740418f610162031c062866725a60342035c3dd0e160d3c19783f520e2216c3cf847b06f1019e03387b307e9019e7ad80b51fce04a41ee83fb045a02cc318915508f61a241664015802a08ec01c40158072019c144919b049a445c041911307ba1c2c2ac819b058e04ec17d836500de07dc035852d06d60054177811908ca2104158884f03ba42e2037c03900ce0a248cd824d07ba1c2c0cd82c705ee0fd2033c2f9007300e48ab83f523360fec1aa837b010615541b685650e061a24059863102de0a7c7f38f5b025202d40338301045643d42e2836b036213843b64067a3360db42b287030d120fec059863122ae0fd414f80ab058d00e614f824d0d9a156401c8369210e0f7403782fb2216020c0358f2f22260dac289851d018e031403382c700e60f0433083f880cf04ec17d801d23d6207c0b1815f00ce18ea06ec0dd0105056e885850080df421c1ee83fb05da01ba064c36902ea137428d92b480df093401c908707ba00241fd829f06721c2c04d8235010500e614f833907ea01bc1e0803906be425c181837f0512418418a82c709320fec0e081ad05d6056c7194039849a0fd41ac829f03e2156436683dd036205e41fd80390e1641c4429885b0e2a1e7c1bc82b9056e03220bcc24d06b207c4366817904de0c5438a90cb10a6103c144417985f604ec1b281f1049a15648a882df03561a24064c63706b2128c37e406f853e0fdc04c8179210e09341fa83590d9a0a7c19c83dd036201bc88180c9005e1d6488982fb06ca04ec0f14179849a1564366829f0c121834144802f229e49342da82c706d601cc0414177867a14d4365809507de14442269019073a1d2c11b414f89f60582066cdd50db63762028c1d505ad0126198833b052500be02490970012032c0248039029e00bc16c847a805f00240248039005e1084065814f0c4a05dc112843b00a23ff477380cd1cd639842008476819b18941a482250876032c2198fdd01a60e1423080cc82ef108431283490b4e05dc1c38223037207e493183b108661adc1534177869201147ee40518c4a08946768ffd19de18ac21981790d6e1ab435c8cc319ee33f40288cf4829f00bc065909701d205cc05780bd029e0f6c7f6902325d614220b9c2c900160b520a7c17b0525003e00783ae805f41848e180cb01d202bc05e8301229e33fc6768375005d00e6024800901960d0c8e48623249a18b430a8165029e199c0bd8537007105960bd8362829f079419a82c081cf0e7c13582790d1a43ba05ec0cb01cd01960bd82e48093002484380bc8013002484382890092019405cc301008720cc2d280c308f2041407e8321062e07f422e804280cb067c18383f104be01940f983110c6e0e6494688570ed60fc41a783ff05da09848bc920e80cb0fc41cc834d0a6e0d3412f85590c6e1d6c188885f251a0fbc42b83ed0ed608f439c829a80930024843828900ca0122045c7f500ba1772024c31101360c1c154832b031e0e641a783f100920a6c0f8825d07fe1a2c713828506f6097a024c717033a0fc427e82a907320c1c12f863703e644440508563221604f41a6854b06260c7418f859302320ffc13091991ac638840ab84810b964aec024808a80cb00248438307051212a400d4009a12e00a41ee83fb00120b9c0db91c30d0a472414f836b258a0f04057848d04660e6c689837319dd002601483dd065e0d3c0a782c704e200241a48625086611cc2658667049a0dac3668119042e1a4a004c02907ba053c1638271065e0d3c14f800906d613d433d924d25e2140c0eb85010c12123412686cd04ce032403283f50eb203fc3be8454801300a414f83dd029e0b1c138832f069e14dc08c81650cce19e4339869302de1dc43bc824d0efa1efc39086cd208e02e4246820703de07c4102862307ea026c02e85010c321194346925b034600842448009095e17bc6fc41658052053c163829f0c2a064c1e0414f8052470c34291c906020a7c1b583c1015e1234962823307363402074c26d0379039e04a848d0529033e116826103724662050c563017e4732044c751092100d61b4802b060e0f74067808905ca140c050812902ea05c428d80c5018e00d40b08fbf093d028622683ef012a14f41b4910b064a0b0419b86cb22ae140c035826b073e108413883570d1a039c16584630efe1d0c3dd816d20d21012044c0cf060e14f41b4910b064a0b0436591570a0601ac135839f04e20d5c3468011025204e4099842101ce0b2c231878109262154062842f01124a3405081770c620d2c28f816504b1004628183690021039e34683570aaa0b2c3bf87850f021e443f18855098210dc94640cf86d2442c192855507ba0b04183836308ca037c06782e481bf025441b8510819f0b0418383630cda0f7429e83370072455c13582c106d2442c19280cf073e108413883050ee21f6c82882d6819f455c13583692216033a01cc2c102320f7414981bd03da024c02f90470e8e1d143af877505060a62015c51300563cbc1cf402b8a52144c28a830701be11d42a285a305ca00ac344915502e609ac34683248057)))) (q (q (q (ReplayFast.packedGroup 6 0x39e40e18dee8027387470c81791c2d00160058009073e01f403f815102ba0b9c18082c1000a45ec0138279085a0dec1aa826b0ab218dc10a868909b602243d788130b1e388472a81a703b6370a002c3010582002c004800f0052042403e807f02a205740ab82e70e2e0b940d1801305560014042808b04fa427a002c1f702a2055c0478005039d004e17281f7073e0d8c1d5811920ea013418981cf1b05003e005800900ce003a008c0731b99003e005800900fa05440ae8157060245ec01482e700ee3fb400881bf01a2004c1cc800f07720ebc6e88d551b3e36dc08581af007212a41bd812f07261cec38587e5059e0efa01ccdd107fa12bc7a582e31b99004e068801305aa0fcc0d68da31c3a358c6db82911c461ab47138e25041e12c41bd832c8027004c0ca82a904aa06b47f382a30e164742009c0131ba2367c6db83f1058a376c3588ddd1ba61c2c0c884231b9a0dec34d8f5c80230e7c149827903da004a005c0cb036e074c18180390526002c8bd8279060207b47f6801280170c0418180cb036e00e414981d902a20b9c16081ed00160b940178093019614f402f811900220d8a01cc1d90606032c0db815102ba055c0ea917b085a358c18082c102323f9c01c836283ab0c0c06581b703aa001c0eb41d98606032c0db847b037a00bc36c81d503af032c01a41d583ee05448f980c883a706dc181839e837f3f9c20f41b782f60022010c3e1004106c61f1802083570f7c010407980f200820d1c449004106861f38020833b1394010419b87ae00820c9c3d5004106461e98020831f0f44010418d879e00820c5c3cd0041060e1e5802082ff0f240104179878e00820bbc3c5004105ce1f5802082b70fa4010414787ca0082041cf6b010504d6221829281d3032c074411385a2112a076c31501d903d607a8756821307d44c74103899a044a07fc5bd1f39039e2809099086903761ec802081a3099c13083f2818714048758434817b114401040b98b2a0082032c5a30602032c01080bd015e4b14830806502ca115c1cd84611a1502c6134826d13a502ae1b883751d25021601287490205020e61e882f049d01ce1da802080df0da47b5818b04a60acc0a3406b8856469a033c35d208a030c1b49113221602e4013404f82120082026c39b004100c625f850b09790086010908705ae013c544855d006202d40038a870a7a1b2c059863100e64c0c026858114fe14fc2238a8107de01ac0338a8280d71194392404f8042421c16b915b210e008402789850d9a0b5c540853700de2a0c2ab846500e6001c543907d00d6020c30085810a82111c53f914d02fe037c1f789d1146e217c80c86310c6e18240008a088107008484382d700e6157c041857914fd020e0109087000e2a1c540806f150611942ab804f02ee2612039d0870042141416b40678042421c03382d680df421c01082d709f6019e18685150099013e843802121660b5a021c0d3201d0086010855f06de001c1d1904320fa141430090b300d61454294817b133626544c986cb07de0c34280855508ca1fec2ce884110a6010c0f0904f0602013c028c5c502dd010e010855f074605ec859850513260dbc3008515061a14042aa800713361b2c821899508ca454c3c3876f20fa01ac385837506ee013c87c830912b50086010817b04650086010830104ae010c010825700d61d6c194819f047200a413b836f00a20cc41be8220804300a413b836f045e006c0f9837b222e0e3c010805100d610840ec401b86de006a029c36f03e60212027c239210e2a24859817b1339001e36c80070b7e00ba003c5bf250e063400386250052188c86b8052804308bc08c838e800f063400392870ca6193c02790230042019c014805280cf17e42fd80070c2a432c339831707150086003864f0bf217ec2a18f811eae19cc35a83170042181c28e857c80a702bc00480e900a5013e852862d00dd001e36c804f005200bc13d818d000e17e4943807300ce0b6410f86050c8501ce00386d9009e00bc30a90cb0d6e01cc35a86a9062a0c4c3c94067801203a481180af00a702f40b98ccf05f607b41778cec800f014c003865680a71b64027802f250e187430980530c4a188c01482fb0d7e19cc0398009015e02f424e81b119ee337c0e98cec809f43ec003c6d9000e00bc28286470db2001c017845b08be429402d80ab0a8649340418679075243c403986490162019a003c0830ce619e40398647249a19243689287000e150c22d845f214a3d5c02d83a9062a0c4c05580b1009e019e4a38066809f13e402740b1a0aa381a055c48b13bd019e0338183037d013e2ba86ab0d720b7416f83950c06197a003c27b250e020c0398647249a1924318802900de18b4865831506260bec00386ab02760b7a003c1b100121b1434486a520f214040278007016e0ed41ad84e51cfd001e004850103620ed42ca8b7b1cfe1f143e5800709ca1dbc1ad824706c5013e1108213009e08e2041c6470db23e0437382a5005d01ce33c848280df00a4230406b874a42cc0358a5b074a425c537835f24c20e8c17e915b139629a4519884d14d501ae0bd897680cf0ecc0df83c707a639e201cc03901ce140201cc46903223f2a00ac36d0aca19048bf40098072498400a83dd07f60bb401c801500ce09341ee80090e160fec03582c704e2) (ReplayFast.packedGroup 6 0xfc2828011007e00ec06580250086457a012c26d0022003c01d803f20fa45ec065855f08fe009421a857904c6282c04a8033042221140398d030396338a019c581007d0096008803b0196010c8884011804a00fc2af803b0196421c28285790c02456c28a8011061a14040ce80550cea00ca012c0cb007e0e0c01d894722b603ac072826d006e009202ac0eb01ca301a01fd0870076100a01ec26b0d1a0e7a01dc0cb013600ec01e813b005e1b6421a803f02a60554099813901ca036c075908722ae051413680a71ee21a3401a80731832325460181810d5633ca01ec03b06d2032c0b880c7018a015401786d9210e09b401a80c90602207c01e815e80ab0da40ba90870a3e144c01d80cb04da03a43db80350c4a15dc07686b2800b207c0b1816105e6001201fc03b06d2032c843800700aa05c40ba851b04da00d418092b5007d0156136813b0266001c843803b019600d4180803f00aa07dc23c4055819600ec84381bc807f060410c803d807a06f201dc09b01e2039406d80eb06d2032c2af907d029200fc2db817503ee42949308129010610d428285790b02456c136811302fa016c34680550076368478e863f0c9249aa02dca93153601cc1f7819d221d00ee037803b008e016a01fc3a3007d016e64a8ca502f2321201fc0cb015e157c1b481750292026c2c3907d01ca03ac282847f086a01d4344807b007e052c0a880690b021b1404f805b014a094203dcc07095a3dc46014075819602bc2af836902ea052425480e501d601bc28280690b020484180805b02d2368401f809f04a101be6078041108a054c6888d1f02f234a2034c5b7019602bc2c384a901ca421c2828f710b02016c13686a300d227740a08a4280d31414843826d22b616fc254907d0aae0154034858f0bf649aa034c3a9024609a405889d5138a119406f406180e6347a02ac50501ca03ac00883030196003c0038719006e02bc4a38c07033a026c21a40378a0a1c6406586010a2a00dc1868501033a00cc33a8c06806f07dc037809b0a0206740398c8a80230c0c18080cb05f60b9c008803704e209b401283630b6e141454d835701b603c438c809b0abe0da4545850102ea15641f7868d00e604a441a843e806f09b451d401184da297a001c0751ba2004461a80371bb601546e680031b923f6c2dd4037800637240088c3500ea37440e88db703264be46e64003802230d403a8dd102e6374c3588075006e367c7a58ddb002230d46e881731ba601846e685e50342000c324864b0d6e375c6ea8dd91bba0a5c00385d50bfa16cc36d865b0de2250420d4061802230d403a81931ba100de01b8dd3002230d403a8dd103263be46e64037802230d403a8dd10bea0ec40f48da11b92376c41c80551b99004603a8dd100d237340c8818b02f2374c0018dcb1e82116c00580751ba201a46e681911ba6062c00186491bae37740bc8dcb1e82117422d80411c2236dc07f8545081644c401b8dc90102376c00880c300c2038c15d84d11b3d0046034801080c301d46e880691b9a06446e9818b000605e46e58041226203fc7a085451c2236dc22d864908ba375c2ef806108ea102c061846900f60efc3f2874f036608b431b85b50845020634484ad0de20af406184db0ac2052c388839280d31d44066800300d201d46e8858f0bca374c0d58dcb008202041d640cd80ea37440a387af1ba501d603a8dd30262372c0668003031a056c6e683191869033628281311b9603342098415044a333c03a8dd3026e37340cd8c3502ba05647e9812e826f04c46e580cd0816104401b84c3187a01d41d881311b960334020806901031174040413189fa01d46e981b1186a05fc4228dcc819b01d46e980cd186a04c46e5817f1b9a13f44224131819a30d4281820a819b01d46e9819b036237346e5850309fa0eda03ac505019a30d403a8f411b961aec6e48ddd07060dd4172804d084901d609880751b9a117427e800700e610d2098c6bb019a30d403a8dcd000605dc6e58fd31bb204c46aa80ff1b920abc14784f700e60b0a097cdc91aaa3764157828f05aa024c22e8008819b033400180751b9a060c6e5901f199e04c40b58d54819b01d40c78dcc80eb01d42648db510a101d62648d9f0bca1aec35786b51bba37246ed82bf025e375c32280cd005e0b8403a9120825f18c4378829707260b8403a92e28233019c1434023a2b6008a08ac19d00e60832038c60d0a7204548b2809880b345ec0dc8071252601640b3411586724392085d07106b504261dc90710725037619f870b06c5026604c860d080d03662af800880473f9c05991551eb6040c01140d5863a09040a6408f826e4152045d0550a2a04dc81b80d88113156c26b85150af90216859800a80bf39e474081791d1500e673b81911ce5009650682631311003e0ab815d02a2002c007855f02ea0da40218850801f157c0ba831b10a201fc07c84df05ea0452005c2fb000b0c0c005800902ba0014180801b001e11c4186400f8016002403e8151001e0014180801b06f601fc1cb8025007247b435886a10d2e017c2c885c30626021410e864f0fea073c321408581aa089202fc1a70812185c1124039801e002c004807d004a05740a880050602006c2c9807f0f5e40dc3a8821b0b1e023c0d38185051a08940a380dd00721c5c41140399c72)) (q (ReplayFast.packedGroup 6 0xba00ac043002a00f4065801b026a0154029801b08be00f40218067007e0a7402a82d504e2032c09a82e907e60d4402486cb005a00a47f3836d22aa04a4088868905960d2c3bf923b064d015622e85a30029006e22f804308ba111c00d805d05c9006e00a845d03e6006a021c06700aa010c22f803d088e01ac1f983ef06aa01bc11f90710ab218dc42b906d0e3e02d421e806300e60cb2037c055056a01ba035c45f00aa010c22382b5005e017686288490f7a01a202ac04308be00f422390270a7600bc14e83ef2061010e033845f08ba00a41f686cb007a0a54143804304ca0d848cd83a70aca43d48aa817505921a241c1812905ce10a2021c043007e0e9a021d07110ae1dac31b87390529005622f845d007a111c00a806b014200bc04f804304ca0a54033828720e2214c421871320c2043a021c067088e00f422e845f014200bc04f806b002a0fbc02a835701220fcc021805c80ab015411f860d021902461f7853920e218dc429906d0f7602d404c806301210286813806b88be00fc22f845d007a111c017806b01420a4a035c447007a117422f802f013e012400a841f05da029c14a828b0a720134033806b0121029e13383790f3a210c8628265016e046204fc09f05390286172808100bb14e402e409f86ce0e9c29a804d00b9024611f829d05160fcc1968637022901ae1a9806b0c1a08fc1f983ef0c6e0e34836406b809242b202ed0c50c1a03ba01ec05d007a3f6c22f845d088e00fc0338803005e40f40dc81bb21ce45ec29e833d001a02842c780fd075a024401385a306024a4c08b816d0e82213c035809b81c60422035c35300d60d8c030826b022a0c92035c2ed01da01ac078409380c20c940398c9080bb00f422f803f00ce070201ec05d20c201741a0803d01f603541c0405d88be00f407c805d2222009a02ec45f007e00bc01e845301f619c41a280f900ce1174005807d00fe444406083ad108a089c323864b0b460174049837506e202ac741817f1cf5024e0408061085a38ea02ec05d01c6024c07482e481270374071804d01d210b4714405d9a8e38cc7548e710462010a01ec45f210e020c22f8067007a421c13c802907e20174013824304aa04ac0a1870b077209c491b81f306b5020e00a822b06f6009a01ec45f007e421c033845d088e020c216839f06aa024c030809b05ca0c941f7803c8137117c843845d03e6442c888811301020c4c18e80f71c76191c113403d84d61564039803d20cd024e22f837b089e3d6c267832501ee01cc671816b1acd020e22f9087010602ec049837b09a6009c0f581990c964aea049c26108be00fc017908700ba009c2108053221602dc19f8313063a0e4c83a82a280bb117c014845d00b9020e22f9087005211747ad911100ba009a036c1f70c9603fc2ed405d8602168c11481cd00ba01b2035c2610085017602a870b00b90186135863704f1017621383ec80ab0cfc026826480870a1c026835a807f00fc09d82fb0a06444c79781670202146c28981c9201d00fe1b2910b007e095c830801c807f409c013801c8067042c19f401d803a002400a8165014e05ec01980430276444c93a80d3024e0bec807815e806700240bd811f004a00bc0a284210db209c401a830504f210b48e78770803b00240bd8055007e005400e809b0a0200f40d48009002a059402a803f003a05ec04d8501060200f41498093004a0da403081390266020c01980a90602052c03582af013e1a0433b805d081a1b12019c13302720da4180842b0786368405c814b00d60abc04f86770d52017412c818101ea0104019819d00e63bba05cc369015305a410c85ac8107054c1de807900e63172030c369060205c406480c7018a0484002815f108a03d4150863b00c1007600e827305e6444c09d879b22a247e406280051016046c357864e80ab020c88b80550f35020e004817b002a026c280803d035201561a28009004a05ec1b4914903ee02a4041824908c2015432c80b8813704f404d81a90d1247b418084fd10761ebc36240ff86264912046c0731cfd00ae066837501bd00567f38f5b210e00ac004919b005e1b6400a402b9eb602ec8aa8fe7020602cc31c80290aca1b4c3b984b8802b45540598103002a023407f817b005503fe36985650a4d03c66348e9f03363a92076ce6318b2066c73440d181da019c1a980d10052032c07882d505161114107852481e3019c014819504aa0aa431b81f1016e1c2c36b842081db08fc0ca82a281d31c2c067824281c70e7c385839281c315fc4c840b9817239d206fce7b1d0605e474840db81b6064c0108ed281b7325c0bc8c8681af060c77a40cd9cc2398c0bc8e6680bf017c73f40b998be060c73e40b786621c2c26340b18d76123a052cedf1da2064c64040959c0e41e4383404ba0ca1af409f842b009501ae7f6900b00d63f42040c363009a0b9203dc0d104f2096c149407580520022037c16f1006114c2fd81e68037168c00d40698a720fbc04c40658c6e02dc94687c90171017e63081831ced016e0c9817918b500e602f803902fe06ac73f4055889a0b92021c007006900fe03280088077038406b803b004200fc6da8cb88077038465e8d0d1b6a00ea01fc0e10042064c684403b8306345a01bcc01180605e46034033806634340bf8d16806706440d58d08804b) (ReplayFast.packedGroup 5 0x39ca002c05f00b6008462e4003a10e010c0058009002a019c002807b0026025c013800303e603440f64013807e002c0048067000a005c0dc807b0036021403f805700ce005c0dc8015015a004c87081a50b1e164432190110ca1004e00181df006a20fc00981590161004e06681c50025006e0058009002a041c08280bb103e006c26f804507620c040588168803704cc00f40058016002400a801b003a00140838105013a02fc0c3881f003f0c040af4005807a002c0048015003600741a282db007e00bc29e833d00ce021403e80470092007c08e813304ea001495a82ad09c2118c33386b50cae18240cb8841108e213c3e980330136121406780808093005426f85d0808f002c004801b05b6168a01ec01b0016002400a801d00ae0b6c01f802f0a7a1b2c03382790772090c08c855907de09fc0c488530f2211942d1835a803b01fc00e80a28037002c0048067007e00bc210802703e6442c189831d008e012401e801b04aa41cc1ad4049807e00bc1c982a320ea0cfa023c03f005e0e7c01890750581010e0058009002a01d417f819f0c4d00f613080b6806b00748f840338016002401f802f00ce0374019401d808200f2005d08701960074003817b007e00940218421006a10b400580591c29002e0bd800b000e032c00e8043006a140c01f8079008e200c850900d05a6024a023c17b00f2002c01f800701960074021803504f247a41cf40438a06032c3418301015a04948d28f8a80630d8c2af85050af2010c54d855906c6011c4c485bf153214f428280bd004a41f452f855f151611f41f786010a2a0c3454a80730d1a019450683690b3205d405a8129087e1f143e387cb0f761c7439981b500620084079404386c61414023898906f6429c54a854108fa010a023d0b306c5010e1b1855d019612a42db836d004a0254043807319e1006600c8f6e8047011c00485bf001241f44bc8023134e269438586010a0a145429f830d133e10d40ce868d00e63c3c83c8ef48047010c4c3800900460db483e8979134a3f9c0948f1322b61a244cf8505009225ac180805080930ba413887f721e60c12021c04324c22532021c043008f421c4c34043801241f44bc834f06de080c7f3812906da3eec05a910b01ce157c2db915520ca48a44ae86890e0a267c0f885550c6206742f540238a861b4c2af8022807b011c083402d89f6022a014c04b25e9006e1dc827104a9005622f908700360054014845d007a111c016846b00861c2c1bb826500ce0fbc12181f100e1010e014846b05ca01a4033803f0f7209e403084a501c500b6843845f0105006e22f801a802b117c00a801b807e))) (q (q (ReplayFast.packedGroup 4 0x9e009800700064bb403b80050c96005400b803b0046012c00ed087003703640398027090e06744c440198c9202ca006c00f0705001e0018019000e1b14363907900a2013a003c0190006001c180800d009e41e41dd86bd0b36163c0198686801b0bec00c8003002600540038435002e11b400d800d00520eaa006c6bd0b0a00344158073038e014a00dc033071100660078013002e1b1c00c8041214500660018845008e006c1ba80191dea01247694019808a006200dc01300060e0c00a8007086a00cc03980030026005421a8031033a211400b8ecd009a008c01280388033010c7714003827a000c00d81670602007400d8027007a00d401f86a10031004e004801280a7198c61d400b886a002c061404b80960ddc0024021804202940bc80528097036c77180d7194d011e023804a80a7060c65040219de602940108c9080a3126c0b44047808e3aec0bc8ea4808f0ecc0bf804680973abc74f81ab1d5901260d58ef6808f3a8c0c88e9e808b05fc0bc8f0a80870644772402d86ee0dc487e8d06800700b400140298052000a01fc14f000500f60448002806b023c0014033a2b6000a017cfbb0005009e8218002803f41f4001401d8ab6000a00dc4f90005005e22d800280271604001400b8a86000a004c5050005001602f800500b6) (ReplayFast.packedGroup 3 0x1162002c0030026001c976864b002a005c00280df001a0844007801d019a008c1ba801a80230044000800f001a0064012801d8006001c97680df019a0dd400e819d01190076001801325da005c0398cf1006611f200cc01100020034001800f0026001c976864b002e0054011801b0056003400980070c9600544a38225029a091401740018002000c009800725da192c00a8017000a00dc02580e5003a008a008c0030026001c9768649002a005c1088021000a012c8438649002a02cc008812d01c100060098017002a000c01380af000e192c9768077000a1924010804b01d6006484389910c6e2564000801f00d9)) (q (ReplayFast.packedGroup 1 0x40198de08003421c00280110026001c00a8017000202bc0fb801f06d2176a002c0050006004c00392ed0c96005400b8211001e0094011801b005a) (ReplayFast.packedGroup 0 0x90026005400180070c96002c0098007002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28280 : (runProg 6 (evenMask 217) (s28280,get4 s28280 0) p28280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h76 h78 h79 h80 h88 h100 h103 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,Z5526,Z1091,Z1091⟩,⟨Z1943,Z6721,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7542,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4024,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1307,(R Z5710 u100 100),Z1307,Z1307⟩,⟨Z2152,Z6844,Z2152,Z2152⟩,⟨(R u124 Z2987 124),(R Z7654 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4548,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z6052,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u76 Z2281 76),Z6982,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3259 u128 128),Z7797,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z797 16),Z4847,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6468 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7248,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1142 u88 88),Z5566,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,Z6751,Z1972,Z1972⟩,⟨(R u120 Z2773 120),(R Z7574 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z283,Z4344,Z283,Z283⟩,⟨Z1344,Z5742,Z1344,Z1344⟩,⟨Z2185,Z6865,Z2185,Z2185⟩,⟨(R u124 Z3033 124),Z7689,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4654,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z6148,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z7008 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩,⟨⟨(R Z930 u84 84),Z4870,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z6535,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z7312,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,Z5606,Z1173,Z1173⟩,⟨(R u39 Z2001 39),Z6800,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2822 120),Z7598,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z332,Z4442,Z332,Z332⟩,⟨Z1374,Z5801,Z1374,Z1374⟩,⟨Z2215,Z6903,Z2215,Z2215⟩,⟨(R (R u124 Z3101 124) u128 128),Z7725,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u76 Z547 76),Z4729,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1528 93),Z6244,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z7110 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3451⟩,⟨⟨Z988,Z5426,Z988,Z988⟩,⟨(R Z1815 u100 100),Z6584,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),Z7495,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1206 20),Z5657,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6822 u88 88),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7633 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z365,(R Z4516 u100 100),Z365,Z365⟩,⟨Z1410,Z5964,Z1410,Z1410⟩,⟨Z2242,Z6961,Z2242,Z2242⟩,⟨Z3182,Z7751,Z3182,Z3182⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4821,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1583 93),(R Z6404 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z7213,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3533⟩,⟨⟨(R u20 Z1005 20),(R Z5467 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1833,(R Z6652 u128 128),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7514,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R Z5532 u100 100),Z1107,Z1107⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,⟨Z2734,Z7546,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R Z5716 u100 100),Z1317,Z1317⟩,⟨Z2159,Z6848,Z2159,Z2159⟩,⟨Z2999,(R (R Z7666 u88 88) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z406,(R Z4556 u100 100),Z406,Z406⟩,⟨(R u29 Z1473 29),Z6072,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z6992,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3267,Z7820,Z3267,Z3267⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4852,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z7257,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5576,Z1146,Z1146⟩,⟨Z1976,Z6755,Z1976,Z1976⟩,⟨Z2777,Z7578,Z2777,Z2777⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨Z1354,(R Z5756 u100 100),Z1354,Z1354⟩,⟨Z2189,(R Z6873 u128 128),Z2189,Z2189⟩,⟨(R u124 Z3080 124),(R Z7696 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z512,Z4672,Z512,Z512⟩,⟨Z1500,Z6179,Z1500,Z1500⟩,⟨Z2329,Z7020,Z2329,Z2329⟩,Z3355⟩,⟨⟨Z934,Z4883,Z934,Z934⟩,⟨(R Z1759 u100 100),Z6544,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2519 113),(R (R Z7342 u88 88) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,(R Z5616 u100 100),Z1192,Z1192⟩,⟨(R u39 Z2031 39),Z6807,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2872 120),Z7606,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4462,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1382,Z5810,Z1382,Z1382⟩,⟨Z2224,(R Z6920 u88 88),Z2224,Z2224⟩,⟨Z3105,(R Z7732 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z557 79),Z4802,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1535 93),Z6264,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z7138,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩,⟨⟨(R u20 Z993 20),Z5443,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,(R Z6599 u128 128),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z7501 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1213 20),(R Z5663 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2110 109),Z6829,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,(R Z7637 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z369,Z4526,Z369,Z369⟩,⟨Z1414,Z5988,Z1414,Z1414⟩,⟨Z2253,Z6966,Z2253,Z2253⟩,⟨(R Z3206 u128 128),Z7769,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4828 u100 100),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6416,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u16 Z2445 16),Z7220,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3539⟩,⟨⟨(R u20 Z1009 20),Z5479,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1837,Z6668,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z7522,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z5537,Z1116,Z1116⟩,⟨Z1961,(R Z6730 u128 128),Z1961,Z1961⟩,⟨(R Z2757 u56 56),Z7559,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,Z4043,Z247,Z247⟩,⟨Z1327,Z5723,Z1327,Z1327⟩,⟨Z2164,Z6852,Z2164,Z2164⟩,⟨(R Z3021 u60 60),(R (R Z7672 u88 88) u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4572 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6088,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6999,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z7835,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4858,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6496,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z7261,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,Z5587,Z1154,Z1154⟩,⟨(R u39 Z1983 39),Z6761,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,Z7582,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),Z4380,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1358,(R Z5772 u100 100),Z1358,Z1358⟩,⟨Z2199,(R Z6882 u128 128),Z2199,Z2199⟩,⟨(R u124 Z3087 124),Z7702,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4688,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1504 29),Z6200,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7029,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3385⟩,⟨⟨Z954,Z4889,Z954,Z954⟩,⟨Z1763,Z6560,Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R Z7352 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R Z1196 u88 88),Z5638,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2037 39),Z6811,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7615,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z356,Z4471,Z356,Z356⟩,⟨Z1388,Z5845,Z1388,Z1388⟩,⟨Z2234,Z6949,Z2234,Z2234⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7737,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z599 76),Z4807,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1555 29),Z6288,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7185,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3503⟩,⟨⟨(R u20 Z997 20),(R Z5454 u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1825,Z6612,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R Z7505 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z5675,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6833,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),(R (R Z7642 u88 88) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z373 16),Z4531,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1436 u12 12) u60 60),Z6004,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6973 u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3216,Z7777,Z3216,Z3216⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4833,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u16 Z1623 16),Z6432,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2455 16),(R Z7236 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3563⟩,⟨⟨(R u29 Z1044 29),Z5497,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6707 u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z7530 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1120,(R Z5544 u100 100),Z1120,Z1120⟩,⟨Z1965,Z6739,Z1965,Z1965⟩,⟨Z2768,(R Z7569 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z267 14),Z4314,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1332,Z5736,Z1332,Z1332⟩,⟨Z2180,Z6856,Z2180,Z2180⟩,⟨(R u124 Z3029 124),(R (R Z7684 u88 88) u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4603,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1488 93),Z6128,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z7003,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩,⟨⟨Z926,(R Z4863 u100 100),Z926,Z926⟩,⟨Z1712,Z6512,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1169,Z5599,Z1169,Z1169⟩,⟨(R u39 Z1990 39),Z6796,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2815 120),Z7591,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z321 u15 15),Z4414,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1364,(R Z5788 u100 100),Z1364,Z1364⟩,⟨Z2211,Z6891,Z2211,Z2211⟩,⟨(R u124 Z3094 124),(R Z7711 u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4704,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6212,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2337 45),(R Z7095 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3420⟩,⟨⟨(R Z983 u84 84),Z4897,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,Z6575,Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z7490,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,Z5652,Z1200,Z1200⟩,⟨(R Z2056 u56 56),(R Z6818 u88 88),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2893,Z7625,Z2893,Z2893⟩⟩,⟨⟨Z360,Z4496,Z360,Z360⟩,⟨Z1406,Z5856,Z1406,Z1406⟩,⟨Z2238,Z6954,Z2238,Z2238⟩,⟨Z3158,(R Z7747 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z606 76),Z4815,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1568 29),(R Z6356 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7206,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3527⟩,⟨⟨(R u20 Z1001 20),Z5459,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1829,(R Z6628 u128 128),Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R Z7509 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4012 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1292 93),Z5700,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2139,Z6840,Z2139,Z2139⟩,⟨(R u124 Z2983 124),(R Z7646 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z386,Z4535,Z386,Z386⟩,⟨(R u124 Z1446 124),Z6020,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2274 124),(R Z6977 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3234,Z7789,Z3234,Z3234⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4840,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1628,(R Z6456 u88 88),Z1628,Z1628⟩,⟨(R Z2482 u128 128),Z7242,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3569⟩,⟨⟨(R u93 Z1076 93),Z5508,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,Z6714,Z1930,Z1930⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7534,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z5527,Z1095,Z1095⟩,⟨Z1945,Z6722,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z7543,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4026,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R Z5711 u100 100),Z1309,Z1309⟩,⟨Z2156,Z6845,Z2156,Z2156⟩,⟨(R u124 Z2988 124),(R (R Z7659 u88 88) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4550,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z6056 u88 88),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6983,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨(R Z3260 u128 128),(R Z7802 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4848,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6472 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7249,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u88 88),Z5567,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,(R Z6752 u88 88),Z1973,Z1973⟩,⟨(R u120 Z2774 120),(R Z7575 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z285,Z4348,Z285,Z285⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨Z2186,Z6866,Z2186,Z2186⟩,⟨(R u124 Z3034 124),Z7690,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4655,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),Z6152,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z7009,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R Z931 u84 84),Z4871,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,Z6536,Z1737,Z1737⟩,⟨(R u113 Z2516 113),(R Z7320 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,Z5607,Z1174,Z1174⟩,⟨(R u39 Z2002 39),Z6803,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2839 u103 103),Z7599,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z334 79),Z4450,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1376,Z5802,Z1376,Z1376⟩,⟨Z2217,(R Z6905 u88 88),Z2217,Z2217⟩,⟨(R u124 Z3102 124),(R Z7726 u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4730,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),(R Z6248 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z7111 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3452⟩,⟨⟨(R u20 Z990 20),Z5429,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1817 u103 103),Z6588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z7497,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1207 20),Z5658,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2083,(R Z6823 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z7634 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,Z4518,Z366,Z366⟩,⟨Z1411,Z5968,Z1411,Z1411⟩,⟨Z2243,Z6962,Z2243,Z2243⟩,⟨Z3183,(R Z7753 u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4824,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1590 93),Z6408,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7215 u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3534⟩,⟨⟨(R u20 Z1006 20),(R Z5468 u100 100),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1834,Z6656,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z7515,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5533,Z1108,Z1108⟩,⟨Z1951,Z6726,Z1951,Z1951⟩,⟨Z2751,Z7548,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5718,Z1321,Z1321⟩,⟨Z2160,Z6849,Z2160,Z2160⟩,⟨Z3011,(R Z7667 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),(R Z4566 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z6076,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6993,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3268,(R Z7822 u128 128),Z3268,Z3268⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4853,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z7258,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3585⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨(R Z1147 u88 88),Z5579,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1978 39),Z6756,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2778,Z7579,Z2778,Z2778⟩⟩,⟨⟨(R Z294 u78 78),Z4366,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1355,(R Z5760 u100 100),Z1355,Z1355⟩,⟨Z2191,Z6876,Z2191,Z2191⟩,⟨(R u124 Z3081 124),Z7697,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4674,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1501 29),(R Z6188 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z7022,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨Z936,Z4884,Z936,Z936⟩,⟨(R Z1760 u100 100),Z6548,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2521 113),Z7343,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5620,Z1193,Z1193⟩,⟨(R u39 Z2032 39),Z6808,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2878 120),(R Z7611 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z353,Z4466,Z353,Z353⟩,⟨Z1383,Z5838,Z1383,Z1383⟩,⟨Z2229,Z6921,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7733,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4803 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1552 u78 78),Z6268,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2381 u78 78),Z7152,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3458⟩,⟨⟨(R u20 Z994 20),(R Z5444 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,(R Z6600 u128 128),Z1822,Z1822⟩,⟨Z2575,(R Z7502 u88 88),Z2575,Z2575⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1215,(R Z5665 u100 100),Z1215,Z1215⟩,⟨(R u109 Z2115 109),Z6830,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,(R Z7638 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z370 16),Z4527,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u20 Z1415 20),Z5992,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6970 u128 128),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3207 u128 128),Z7770,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4829,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1594 93),Z6420,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2451 16),Z7221,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3540⟩,⟨⟨(R u20 Z1011 20),Z5488,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1838,(R Z6672 u128 128),Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z7523,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z5540,Z1117,Z1117⟩,⟨Z1962,Z6735,Z1962,Z1962⟩,⟨(R u120 Z2762 120),(R Z7565 u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4044,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1328,Z5724,Z1328,Z1328⟩,⟨Z2171,Z6853,Z2171,Z2171⟩,⟨(R Z3023 u60 60),(R (R Z7677 u88 88) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4584 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z6108,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R Z7000 u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7844,Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z4859 u100 100),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6500,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z7262,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R Z5588 u100 100),Z1155,Z1155⟩,⟨(R u39 Z1984 39),Z6793,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2801 39),(R Z7587 u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z299 u78 78),Z4401,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1359,(R Z5774 u100 100),Z1359,Z1359⟩,⟨Z2205,Z6887,Z2205,Z2205⟩,⟨(R u124 Z3088 124),Z7703,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4692,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1505 29),Z6203,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z7083 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3399⟩,⟨⟨Z962,Z4892,Z962,Z962⟩,⟨Z1765,Z6564,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z7377,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z5641,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2039 39),Z6812,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7617 u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z357,Z4472,Z357,Z357⟩,⟨Z1394,Z5846,Z1394,Z1394⟩,⟨Z2235,Z6950,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7740 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z600 76),Z4808,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1557 29),(R Z6292 u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z7202,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3506⟩,⟨⟨(R u20 Z998 20),Z5455,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1826,Z6616,Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R Z7506 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5678,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6836,Z2133,Z2133⟩,⟨(R u124 Z2973 124),(R Z7643 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z376,Z4532,Z376,Z376⟩,⟨(R u76 Z1442 76),Z6008,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2269,(R Z6974 u88 88),Z2269,Z2269⟩,⟨Z3228,Z7778,Z3228,Z3228⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4837,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1624,Z6436,Z1624,Z1624⟩,⟨Z2456,(R (R Z7237 u88 88) u128 128),Z2456,Z2456⟩,Z3564⟩,⟨⟨(R u29 Z1057 29),Z5498,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R Z6708 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z7531,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R Z5546 u100 100),Z1121,Z1121⟩,⟨Z1967,Z6740,Z1967,Z1967⟩,⟨Z2770,(R Z7570 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z270,Z4326,Z270,Z270⟩,⟨Z1333,Z5737,Z1333,Z1333⟩,⟨Z2182,(R Z6862 u128 128),Z2182,Z2182⟩,⟨(R u124 Z3030 124),(R (R Z7686 u88 88) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4604,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z6132,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z7004,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩,⟨⟨Z927,(R Z4866 u100 100),Z927,Z927⟩,⟨Z1723,Z6516,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z7285,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1170,Z5601,Z1170,Z1170⟩,⟨(R u39 Z1996 39),Z6797,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2817 120),Z7593,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4422,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1368,Z5796,Z1368,Z1368⟩,⟨Z2212,Z6893,Z2212,Z2212⟩,⟨(R u124 Z3098 124),Z7712,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4706,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1509 29),Z6224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7098,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3422⟩,⟨⟨(R Z984 u84 84),Z4903,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6576,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z7492,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1202 20),(R Z5653 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u120 Z2070 120),(R Z6819 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2895 49),(R Z7626 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z361 16),Z4506,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1407,Z5862,Z1407,Z1407⟩,⟨Z2239,Z6956,Z2239,Z2239⟩,⟨Z3169,Z7748,Z3169,Z3169⟩⟩,⟨⟨(R u76 Z607 76),(R Z4816 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1580 93),Z6367,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z7207,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩,⟨⟨(R u20 Z1002 20),Z5462,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1830,Z6632,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z7510 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4015,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1293 93),Z5701,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z6841,Z2146,Z2146⟩,⟨(R u124 Z2984 124),(R (R Z7651 u88 88) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z392,Z4536,Z392,Z392⟩,⟨(R u124 (R u76 Z1449 76) 124),Z6024,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u76 Z2275 76),(R Z6979 u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3235,(R Z7790 u128 128),Z3235,Z3235⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4842,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6459 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),Z7245,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3570⟩,⟨⟨(R u93 Z1077 93),Z5510,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6717,Z1936,Z1936⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7538 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1101,Z5530,Z1101,Z1101⟩,⟨Z1946,Z6723,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z7544,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4027,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,(R Z5712 u100 100),Z1310,Z1310⟩,⟨Z2157,Z6846,Z2157,Z2157⟩,⟨Z2991,(R Z7660 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4551,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1469 29),Z6064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6986,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R Z3261 u128 128),Z7810,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4849 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6476 u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2492 49),Z7250,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1144 u88 88),Z5572,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,Z6753,Z1974,Z1974⟩,⟨(R u120 Z2775 120),(R Z7576 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z286,Z4350,Z286,Z286⟩,⟨Z1348,Z5746,Z1348,Z1348⟩,⟨Z2187,Z6867,Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z7691,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4656,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),Z6156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z7016,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨(R Z932 u84 84),Z4874,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z6540,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z7332 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R Z5611 u100 100),Z1187,Z1187⟩,⟨(R u39 Z2003 39),(R Z6805 u128 128),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2867 120),(R Z7604 u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4451,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1380,Z5806,Z1380,Z1380⟩,⟨Z2220,Z6906,Z2220,Z2220⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7729 u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4732,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1531 93),Z6252,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z7117 u88 88) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3454⟩,⟨⟨(R u20 Z991 20),Z5432,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,Z6592,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z7498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1209,Z5661,Z1209,Z1209⟩,⟨(R u45 Z2084 45),(R Z6826 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z7635 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z367 16),Z4519,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨Z2244,Z6964,Z2244,Z2244⟩,⟨Z3203,(R Z7758 u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z615 76),Z4825,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6412,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7216,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3536⟩,⟨⟨(R u20 Z1007 20),(R Z5472 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1835,Z6660,Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z7516,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z5535,Z1111,Z1111⟩,⟨Z1956,Z6728,Z1956,Z1956⟩,⟨Z2754,(R Z7551 u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z5719,Z1322,Z1322⟩,⟨Z2161,Z6850,Z2161,Z2161⟩,⟨Z3018,(R Z7668 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4568 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),Z6080,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6994,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,Z7825,Z3274,Z3274⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4854,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6491 u88 88) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z7259,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5580,Z1148,Z1148⟩,⟨(R u39 Z1980 39),Z6757,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2780,Z7580,Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),Z4378,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1356,(R Z5768 u100 100),Z1356,Z1356⟩,⟨Z2197,(R Z6877 u128 128),Z2197,Z2197⟩,⟨(R u124 Z3082 124),Z7698,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4675,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1502 29),Z6192,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z7024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨(R u20 Z941 20),Z4887,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1761 u100 100),Z6552,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2523 49),Z7344,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z5632,Z1194,Z1194⟩,⟨(R u39 Z2034 39),Z6809,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7612,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z354,Z4468,Z354,Z354⟩,⟨Z1384,Z5841,Z1384,Z1384⟩,⟨Z2231,Z6946,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7734,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z594 76),Z4804,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,Z6272,Z1553,Z1553⟩,⟨Z2382,Z7165,Z2382,Z2382⟩,Z3496⟩,⟨⟨(R u20 Z995 20),Z5449,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1823,Z6604,Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R Z7503 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1218 20),(R Z5667 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2116 109),Z6831,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z7640 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z371 16),Z4528,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u20 Z1418 20),Z5996,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6971 u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3208 u128 128),(R Z7775 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4831,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6424,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u16 Z2453 16),Z7224,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3542⟩,⟨⟨(R u20 Z1014 20),Z5489,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1871,Z6676,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z7524,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z5541,Z1118,Z1118⟩,⟨Z1963,(R Z6736 u88 88),Z1963,Z1963⟩,⟨(R u120 Z2763 120),(R Z7567 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4046,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1329,Z5732,Z1329,Z1329⟩,⟨Z2176,Z6854,Z2176,Z2176⟩,⟨(R u124 Z3026 124),(R Z7680 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4588 u100 100),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1485 93),Z6120,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z7001,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,Z7846,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z894 20),(R Z4861 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6504,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7264 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1164,Z5593,Z1164,Z1164⟩,⟨(R u39 Z1987 39),(R Z6794 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2804 39),Z7588,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨Z1360,(R Z5781 u100 100),Z1360,Z1360⟩,⟨Z2209,Z6888,Z2209,Z2209⟩,⟨(R u124 Z3092 124),(R Z7704 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4702,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6204,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2335 45),Z7087,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3413⟩,⟨⟨Z979,Z4893,Z979,Z979⟩,⟨(R u39 Z1770 39),(R Z6568 u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),Z7390,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z5645,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,Z6815,Z2041,Z2041⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7619,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z358 16),Z4494,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1395,Z5852,Z1395,Z1395⟩,⟨Z2236,Z6951,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7741,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z601 76),Z4811,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1564 29),Z6351,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7203 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3510⟩,⟨⟨(R u20 Z999 20),Z5457,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1827,Z6620,Z1827,Z1827⟩,⟨(R u49 Z2586 49),(R Z7507 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4010 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z5688,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6838 u128 128),Z2136,Z2136⟩,⟨(R u124 Z2975 124),(R Z7644 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z380,Z4533,Z380,Z380⟩,⟨(R u124 Z1443 124),Z6012,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2271 124),(R Z6975 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3229,(R Z7781 u128 128),Z3229,Z3229⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4838,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u16 Z1625 16),(R Z6448 u128 128),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2466,Z7238,Z2466,Z2466⟩,Z3566⟩,⟨⟨Z1065,Z5501,Z1065,Z1065⟩,⟨(R Z1920 u103 103),(R Z6712 u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,Z7532,Z2628,Z2628⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,Z5554,Z1139,Z1139⟩,⟨Z1970,Z6741,Z1970,Z1970⟩,⟨(R u120 Z2771 120),(R Z7571 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z276,Z4328,Z276,Z276⟩,⟨Z1335,Z5738,Z1335,Z1335⟩,⟨Z2183,Z6863,Z2183,Z2183⟩,⟨(R u124 Z3031 124),(R (R Z7687 u88 88) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4620,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),Z6136,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z7006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩,⟨⟨Z928,(R Z4867 u100 100),Z928,Z928⟩,⟨Z1733,Z6524,Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z7290,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,Z5602,Z1171,Z1171⟩,⟨(R u39 Z1998 39),Z6798,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2818 120),(R Z7596 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z329,Z4426,Z329,Z329⟩,⟨Z1369,Z5797,Z1369,Z1369⟩,⟨Z2213,Z6894,Z2213,Z2213⟩,⟨(R (R u124 Z3099 124) u128 128),Z7714,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4707,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6231 u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7100,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3427⟩,⟨⟨(R Z985 u84 84),Z5420,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6579,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),Z7493,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3888,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,Z5654,Z1203,Z1203⟩,⟨(R u120 Z2072 120),(R Z6820 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2921 113),(R Z7629 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z363,(R Z4514 u100 100),Z363,Z363⟩,⟨Z1408,Z5868,Z1408,Z1408⟩,⟨Z2240,(R Z6958 u128 128),Z2240,Z2240⟩,⟨Z3176,Z7749,Z3176,Z3176⟩⟩,⟨⟨(R u76 Z611 76),Z4817,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1581 93),(R Z6399 u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z7208,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3530⟩,⟨⟨(R u20 Z1003 20),Z5463,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1831,Z6644,Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R (R Z7511 u88 88) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4016,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1299 93),Z5707,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6842,Z2150,Z2150⟩,⟨(R u124 Z2985 124),(R Z7652 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4546,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1451 76),(R Z6028 u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z6980 u88 88),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3237,(R Z7793 u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4843,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6460 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7246,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3572⟩,⟨⟨(R u93 Z1082 93),Z5516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6718,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z7539,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1105,Z5531,Z1105,Z1105⟩,⟨Z1948,Z6724,Z1948,Z1948⟩,⟨Z2731,(R Z7545 u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R Z5715 u100 100),Z1315,Z1315⟩,⟨Z2158,(R Z6847 u128 128),Z2158,Z2158⟩,⟨Z2997,(R Z7661 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4552,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1470 29),Z6068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z6991 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3263,Z7818,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4850,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z6480 u88 88),Z1659,Z1659⟩,⟨(R u49 Z2495 49),Z7254,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),Z5575,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z6754,Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R (R Z7577 u88 88) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z289,Z4351,Z289,Z289⟩,⟨Z1353,Z5752,Z1353,Z1353⟩,⟨Z2188,(R Z6868 u128 128),Z2188,Z2188⟩,⟨Z3051,Z7694,Z3051,Z3051⟩⟩,⟨⟨(R Z510 u78 78),Z4668,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6164,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7017,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3352⟩,⟨⟨(R Z933 u84 84),Z4875,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z6543,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z7341 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,(R Z5612 u100 100),Z1190,Z1190⟩,⟨Z2030,(R Z6806 u88 88),Z2030,Z2030⟩,⟨(R u120 Z2869 120),Z7605,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4452,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z5809,Z1381,Z1381⟩,⟨Z2223,Z6911,Z2223,Z2223⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7731 u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4799,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1533 93),Z6256,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z7127 u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3455⟩,⟨⟨(R u20 Z992 20),Z5438,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,Z6596,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z7500 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1212 20),Z5662,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2095 45),(R (R Z6828 u88 88) u128 128),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,(R Z7636 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z368 16),Z4520,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1413,(R Z5984 u88 88),Z1413,Z1413⟩,⟨Z2247,Z6965,Z2247,Z2247⟩,⟨(R Z3205 u128 128),Z7761,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4827,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1592 93),Z6415,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z7218,Z2435,Z2435⟩,Z3538⟩,⟨⟨(R u20 Z1008 20),Z5476,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1836,Z6664,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R Z7521 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5536,Z1114,Z1114⟩,⟨Z1957,Z6729,Z1957,Z1957⟩,⟨(R Z2756 u56 56),(R Z7556 u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z244 u77 77),Z4042,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1323,Z5720,Z1323,Z1323⟩,⟨Z2162,Z6851,Z2162,Z2162⟩,⟨(R Z3020 u60 60),(R Z7669 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4570 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1481 29),Z6084,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2307 45),Z6995,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3280,(R Z7832 u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4857,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6492 u88 88) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7260,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,Z5586,Z1151,Z1151⟩,⟨(R u39 Z1981 39),Z6758,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2785,Z7581,Z2785,Z2785⟩⟩,⟨⟨(R Z297 u78 78),Z4379,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1357,(R Z5769 u100 100),Z1357,Z1357⟩,⟨Z2198,(R Z6880 u128 128),Z2198,Z2198⟩,⟨(R u124 Z3086 124),Z7699,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4676,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6196,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2332 45),(R Z7026 u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨(R u20 Z942 20),Z4888,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1762 u100 100),Z6556,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),Z7345,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R Z1195 u88 88),Z5633,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2035 39),Z6810,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7614,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z355 16),Z4470,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1385,Z5842,Z1385,Z1385⟩,⟨Z2232,(R Z6947 u88 88),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7735,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z595 76),Z4806,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1554 29),Z6284,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R Z7176 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩,⟨⟨(R u20 Z996 20),Z5452,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1824,Z6608,Z1824,Z1824⟩,⟨(R u49 Z2577 49),(R Z7504 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5670 u100 100),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6832,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2967 u60 60),(R Z7641 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z372,Z4530,Z372,Z372⟩,⟨(R u20 Z1424 20),Z6000,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6972 u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3209,Z7776,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z767 79),Z4832,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1606,Z6428,Z1606,Z1606⟩,⟨(R u16 Z2454 16),(R Z7227 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3543⟩,⟨⟨Z1042,Z5494,Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6684,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2615 113),Z7525,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,(R Z5542 u100 100),Z1119,Z1119⟩,⟨Z1964,Z6738,Z1964,Z1964⟩,⟨(R u120 Z2764 120),(R Z7568 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z263,Z4047,Z263,Z263⟩,⟨Z1330,Z5733,Z1330,Z1330⟩,⟨Z2177,(R Z6855 u128 128),Z2177,Z2177⟩,⟨(R u124 Z3028 124),(R (R Z7681 u88 88) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨(R u93 Z1486 93),(R Z6124 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7002,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3324,(R Z7848 u128 128),Z3324,Z3324⟩⟩,⟨⟨Z908,(R Z4862 u100 100),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z7272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R Z5598 u100 100),Z1167,Z1167⟩,⟨(R u39 Z1989 39),Z6795,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2807 39),Z7590,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z310 39),Z4403,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1362,(R Z5782 u100 100),Z1362,Z1362⟩,⟨Z2210,(R Z6889 u88 88),Z2210,Z2210⟩,⟨(R u124 Z3093 124),Z7705,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4703,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),Z6208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7088,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3417⟩,⟨⟨Z980,Z4896,Z980,Z980⟩,⟨Z1789,Z6572,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z7489 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5646,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,(R Z6817 u128 128),Z2043,Z2043⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7622 u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z359,Z4495,Z359,Z359⟩,⟨Z1402,Z5855,Z1402,Z1402⟩,⟨Z2237,Z6953,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7742,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),Z4812,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1566 29),(R Z6355 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z7204,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3521⟩,⟨⟨(R u20 Z1000 20),Z5458,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1828,Z6624,Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R Z7508 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R Z4011 u100 100),Z141,Z141⟩,⟨(R u93 Z1287 93),Z5693,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z6839,Z2138,Z2138⟩,⟨(R u124 Z2976 124),(R Z7645 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z383,Z4534,Z383,Z383⟩,⟨(R u76 Z1445 76),Z6016,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2272 76),(R Z6976 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3232,(R Z7786 u128 128),Z3232,Z3232⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4839 u100 100),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u16 Z1626 16),(R Z6452 u88 88),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2472,Z7239,Z2472,Z2472⟩,Z3568⟩,⟨⟨(R u93 Z1070 93),Z5502,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R (R Z2649 u56 56) u60 60),Z7533,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5558,Z1140,Z1140⟩,⟨Z1971,Z6750,Z1971,Z1971⟩,⟨(R u120 Z2772 120),(R Z7572 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z277,Z4336,Z277,Z277⟩,⟨Z1342,Z5741,Z1342,Z1342⟩,⟨Z2184,Z6864,Z2184,Z2184⟩,⟨(R u124 Z3032 124),Z7688,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4652,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),Z6140,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z7007,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3335⟩,⟨⟨Z929,Z4869,Z929,Z929⟩,⟨Z1735,(R Z6532 u128 128),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z7308 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z5603,Z1172,Z1172⟩,⟨(R u39 Z1999 39),Z6799,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2820 120),Z7597,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4428,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,Z5800,Z1370,Z1370⟩,⟨Z2214,Z6895,Z2214,Z2214⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7717 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u76 Z546 76),Z4708,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),(R Z6232 u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z7106 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3430⟩,⟨⟨(R Z986 u84 84),Z5424,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6580,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),Z7494,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1204,Z5656,Z1204,Z1204⟩,⟨(R u120 Z2076 120),(R Z6821 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2927 113),(R Z7631 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4515 u100 100),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1409,Z5960,Z1409,Z1409⟩,⟨Z2241,(R Z6959 u88 88),Z2241,Z2241⟩,⟨Z3181,Z7750,Z3181,Z3181⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4819,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6400 u128 128),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7209,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3531⟩,⟨⟨(R u20 Z1004 20),(R Z5464 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1832,(R Z6651 u128 128),Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z7513,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4023,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1304,(R Z5708 u100 100),Z1304,Z1304⟩,⟨Z2151,Z6843,Z2151,Z2151⟩,⟨(R u124 Z2986 124),(R Z7653 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4547,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 Z1452 124),Z6032,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2280 124),(R (R Z6981 u88 88) u128 128),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3258 u128 128),(R Z7795 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4844,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6464 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7247 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3574⟩,⟨⟨(R u93 Z1083 93),Z5521,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1941,(R Z6719 u88 88),Z1941,Z1941⟩,⟨(R u49 Z2688 49),Z7540,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28280 ok28280)
