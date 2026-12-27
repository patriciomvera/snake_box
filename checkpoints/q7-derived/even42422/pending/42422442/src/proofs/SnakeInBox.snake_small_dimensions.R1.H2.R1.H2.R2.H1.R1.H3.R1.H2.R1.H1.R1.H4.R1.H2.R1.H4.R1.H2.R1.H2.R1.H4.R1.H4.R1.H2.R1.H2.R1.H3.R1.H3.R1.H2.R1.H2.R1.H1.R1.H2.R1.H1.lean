import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104597410012) (lf 1062958374113345606) (lf 57349)) (node (lf 126455045701766) (lf 963856087936163868) (lf 1062931982679834646) (lf 126455045701766)) (node (lf 11806208975238779568176) (lf 13422362678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321375) (lf 7822338317239982850094) (lf 15101321375) (lf 15101321375))) (node (node (lf 9195012228) (lf 3227943) (lf 7674638242969750470664) (lf 9195012228)) (node (lf 8707709976289488486540) (lf 864786796906020910) (lf 7674674288259443916838) (lf 8707709976289488486540)) (node (lf 1663051) (lf 954848888546983964) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9298059838636526469184) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 9002803818478277361676) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 954875276826345539) (lf 1098992666072973380) (lf 31339638464533)) (node (lf 123159329734856) (lf 900806791724974110) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167116) (lf 828747552714588168) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164998020038606860) (lf 1335336) (lf 7305649324896429572116) (lf 10478164998020038606860)) (node (lf 136352328261812) (lf 95668115193886) (lf 136352328261812) (lf 136352328261812)) (node (lf 119311441764553) (lf 1080976068271767592) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104933028069) (lf 118757658902550) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1335435) (lf 7584096321) (lf 1108015261108060268) (lf 1335435)) (node (lf 57728185999397) (lf 864777994370547742) (lf 8560036937906308562980) (lf 57728185999397)) (node (lf 46734143692805) (lf 136352327729216) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 7527136372163099492404) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3391797) (lf 1062924286098440200) (lf 24740957888523)) (node (lf 11879702699) (lf 864790088998453300) (lf 9076861025044543668262) (lf 11879702699)) (node (lf 100344237589254090412032012) (lf 7822230220953321111580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 7822338331533634011208) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136283269) (lf 3318163) (lf 1062968268711362572) (lf 117110136283269)) (node (lf 101716973625493) (lf 136347495546947) (lf 1062968273274765392) (lf 101716973625493)) (node (lf 51132995510293) (lf 8855337962174994251806) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695729) (lf 85221546950668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12819095703) (lf 12885450816) (lf 972878684514353172) (lf 12819095703)) (node (lf 1564861) (lf 442408) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 783720898397323308) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 118758262923300) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 666607516205088776) (lf 9463472261)) (node (lf 1417261) (lf 10939187240) (lf 8707691955289546227748) (lf 1417261)) (node (lf 963880284776317062) (lf 138552156323916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 1116991671688085556) (lf 1990891) (lf 1990891))) (node (node (lf 918820095354028164) (lf 3350935) (lf 9076861008551869251592) (lf 918820095354028164)) (node (lf 35737416622121) (lf 123156241842230) (lf 1044953872617766960) (lf 35737416622121)) (node (lf 44535523139599) (lf 1080949679992717340) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742795) (lf 1117004865827618892) (lf 7315742795) (lf 7315742795))) (node (node (lf 47832446984211) (lf 3457387) (lf 738668408778031118) (lf 47832446984211)) (node (lf 65424767508503) (lf 1080987063388209219) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 9298275992726942973982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 85221681168398) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 352291) (lf 14362001475) (lf 1098997066267262996) (lf 352291)) (node (lf 4094074925) (lf 112161729380396) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 900814488709169196) (lf 1663131) (lf 1663131)) (node (lf 8121147497) (lf 828759098861748272) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 7305649318299359805448) (lf 4765048839)) (node (lf 97318390292621) (lf 918841537910636588) (lf 9002947946860493013028) (lf 97318390292621)) (node (lf 119311039013063) (lf 131956428636256) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778560549) (lf 112155421147190) (lf 6778560549) (lf 6778560549))) (node (node (lf 86871016292486) (lf 3457353) (lf 7674584201973245181964) (lf 86871016292486)) (node (lf 1080969475564880044) (lf 1008911880586788928) (lf 8707800052675719594040) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 9150359766565317345310) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 9150666047623862812768) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 153935386165268) (lf 3187075) (lf 118756785815566) (lf 153935386165268)) (node (lf 4362543159) (lf 94568469331996) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 1135006070465789992) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727597867109) (lf 118757188132884) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1026919682631049378) (lf 711654507528044572) (lf 6789194535126662774806) (lf 1026919682631049378)) (node (lf 9298023808193998979228) (lf 123156980039726) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101304989) (lf 7527082325669036064814) (lf 15101304989) (lf 15101304989)) (node (lf 136904835801273) (lf 1044936279022436408) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 155659) (lf 1139544861982818492) (lf 1044949473161969744) (lf 155659)) (node (lf 22542605918217) (lf 1116982328255512604) (lf 8707800033984021921814) (lf 22542605918217)) (node (lf 12953559225) (lf 14362001462) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 954858784151945262) (lf 1843297) (lf 1843297))) (node (node (lf 13422895238) (lf 3391789) (lf 9002803816279254106120) (lf 13422895238)) (node (lf 26941189349415) (lf 107214061289518) (lf 9002839861568947552294) (lf 26941189349415)) (node (lf 15772262603) (lf 7379472334386467536924) (lf 15772262603) (lf 15772262603)) (node (lf 1892551) (lf 8855355995265201438784) (lf 1892551) (lf 1892551))) (node (node (lf 1946329093) (lf 3359063) (lf 8560117989505461846028) (lf 1946329093)) (node (lf 93089501971846011145191444) (lf 1080976068271767619) (lf 135254426697796) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 1080950779504148510) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 118757658787848) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832345229) (lf 13087637548) (lf 8707601874500905631764) (lf 14832345229)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 136903762043081) (lf 131948912164904) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641205941) (lf 1098963531296833558) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 8559919828922833928200) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 963859941058854942) (lf 792723698934480932) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 116561655005256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 9298023803242437673012) (lf 942187) (lf 942187))) (node (node (lf 9887652997285959254020) (lf 3359031) (lf 8560181037701221892104) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 954862087988478004) (lf 972878686393401392) (lf 12819243183)) (node (lf 130306155323595) (lf 1116978477548355612) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915977) (lf 954873077803106376) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087049461892) (lf 3473761) (lf 972858892902105102) (lf 954862087049461892)) (node (lf 134702322458773) (lf 1008922871206674499) (lf 1062977069904658536) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 7896125284738862252062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584161873) (lf 1044920335097200652) (lf 7584161873) (lf 7584161873))) (node (node (lf 12953313437) (lf 13423370312) (lf 891794094777991188) (lf 12953313437)) (node (lf 1564851) (lf 639016) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 7527082324569524437036) (lf 1007711) (lf 1007711)) (node (lf 113038991888536552793096246) (lf 1107975678689460260) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 8707529810309797806088) (lf 11074117765)) (node (lf 26941055082509) (lf 123156241842216) (lf 118758262210596) (lf 26941055082509)) (node (lf 1646665) (lf 16107044942) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 9298113875234985246772) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707908) (lf 3522881) (lf 972855594232954892) (lf 918828892453707908)) (node (lf 62125695672361) (lf 136347495456822) (lf 9076861030542101807152) (lf 62125695672361)) (node (lf 52232104501263) (lf 9298113862040845713436) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726059) (lf 9150539935839179931724) (lf 15906726059) (lf 15906726059))) (node (node (lf 86871553228934) (lf 3482023) (lf 8560027918612425900046) (lf 86871553228934)) (node (lf 93694038668630720082395158) (lf 1135030259721961539) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 918828887084204072) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1044920335231418382) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 15033172035) (lf 6493992586751244533782) (lf 1400995)) (node (lf 8389107757) (lf 123156845821996) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 9298059827641410191404) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 936845489918836784) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 8707601867903835865096) (lf 13355786375)) (node (lf 103915728511141) (lf 1008900885470511148) (lf 1098997067341004836) (lf 103915728511141)) (node (lf 119310502125705) (lf 138554572243056) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 116553870327862) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3457357) (lf 9002749775282748817420) (lf 783713206178758790)) (node (lf 131954281685164) (lf 1080971125838446656) (lf 8707908139066776682552) (lf 131954281685164)) (node (lf 62128917192781) (lf 7084333437505344225310) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 85221547401228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 237595) (lf 3416479) (lf 1098997065864609806) (lf 237595)) (node (lf 8120639543) (lf 105563585773596) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 131948911968296) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 1062934734143586324) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30239724216359) (lf 783715955829489692) (lf 8707655918795945803798) (lf 30239724216359)) (node (lf 4362592287) (lf 12080037940) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 900815587817996334) (lf 16980353229) (lf 16980353229)) (node (lf 9187586568371679461560) (lf 108862053597252) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204357) (lf 8389599329) (lf 127557845606504) (lf 1204357)) (node (lf 57727649128487) (lf 89620801191966) (lf 8707908120375079010326) (lf 57727649128487)) (node (lf 565315) (lf 16912449590) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 9150666020136072118318) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9597722763) (lf 3408175) (lf 972878683709046792) (lf 9597722763)) (node (lf 34637770711055) (lf 1008901980485607470) (lf 972891879862042662) (lf 34637770711055)) (node (lf 44535388921925) (lf 783712100693688348) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 1116998268757852224) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465157) (lf 3490135) (lf 1062926485121695756) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 1135019264605519939) (lf 8560226107782356140102) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 7527136360068471586846) (lf 14430150867) (lf 14430150867)) (node (lf 16175128751) (lf 1107970729612066824) (lf 16175128751) (lf 16175128751))) (node (node (lf 1302559) (lf 12080930868) (lf 9002758786880050085908) (lf 1302559)) (node (lf 516147) (lf 117658348077086) (lf 516147) (lf 516147)) (node (lf 136904298930377) (lf 1008923970718318632) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664330421) (lf 828752501791981604) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 6789041405042750504968) (lf 2483101701)) (node (lf 3154468875) (lf 1080950779504255006) (lf 8560081973902582349860) (lf 3154468875)) (node (lf 56630687948871) (lf 136352864600136) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925349) (lf 8265042163909842763828) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3506487) (lf 8560226073697495678984) (lf 95118293049483)) (node (lf 12819226791) (lf 1116991671687995444) (lf 9076626843361478115376) (lf 12819226791)) (node (lf 130306155323533) (lf 7822284264148849655836) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 8855392028460266979400) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080563219) (lf 3162467) (lf 6493929531958414721038) (lf 2080563219)) (node (lf 9002839869819446395028) (lf 1135023665269669972) (lf 1108015265201700972) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 963857187447881758) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177961) (lf 1107970729880502284) (lf 16175177961) (lf 16175177961))) (node (node (lf 12886196380) (lf 13691805772) (lf 7674737328758622568468) (lf 12886196380)) (node (lf 1466523) (lf 16107044904) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 9150395803058917769260) (lf 1810643) (lf 1810643)) (node (lf 16712130775) (lf 91269867536422) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 7674521149379438624776) (lf 1006706695)) (node (lf 59926403915789) (lf 138549404860456) (lf 972886382169604132) (lf 59926403915789)) (node (lf 57729796874311) (lf 123159530176596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 105558351282230) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863667727) (lf 3227973) (lf 6051207673089068548108) (lf 43433863667727)) (node (lf 91882494649641645491191848) (lf 918839888039215168) (lf 1044936275599589432) (lf 91882494649641645491191848)) (node (lf 12322848423588720623630) (lf 1080950779504033822) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1941613) (lf 9298276018015710412876) (lf 1941613) (lf 1941613))) (node (node (lf 117658348609670) (lf 3342709) (lf 8560036925811680657422) (lf 117658348609670)) (node (lf 93696104730989123407757334) (lf 1135039058432458864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672326) (lf 95661135872040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 698140415546802196) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044227608610) (lf 16107724912) (lf 7674584207470803320854) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 98967723868206) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 8855355984270085161004) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554777) (lf 1098975076504469552) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 7674593206973476683784) (lf 11208417415)) (node (lf 130304812916909) (lf 1116987276527599660) (lf 6789194543922755797030) (lf 130304812916909)) (node (lf 128107132035209) (lf 6641539521041959993372) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1135023662652096566) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3408207) (lf 972868788372684812) (lf 5570207763)) (node (lf 7717953587) (lf 1135012670153392192) (lf 118760543928388) (lf 7717953587)) (node (lf 12396716465226540220488) (lf 9297942726354516951070) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057823917) (lf 135250333098102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 3244417) (lf 6493929535256949604372) (lf 1269907)) (node (lf 3825639465) (lf 116558702215196) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1080969471201902632) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434528969722038816768052) (lf 747680004065943574) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 56628540203047) (lf 89620667088924) (lf 7674674279463350894614) (lf 56628540203047)) (node (lf 12953575599) (lf 12080234548) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1008901980485500974) (lf 6510338135) (lf 6510338135)) (node (lf 1007731) (lf 127553751547972) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204359) (lf 8389402689) (lf 1099005862830047336) (lf 1204359)) (node (lf 31339370061861) (lf 810737553727979550) (lf 747687702660694052) (lf 31339370061861)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 1080962874132054068) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624270987) (lf 3178801) (lf 891787497708224520) (lf 13624270987)) (node (lf 11142112670088899674126) (lf 1135002771931029550) (lf 1062968270456193062) (lf 11142112670088899674126)) (node (lf 44535388872717) (lf 9150368772665060474908) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 9298167925027583557696) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 3440987) (lf 8707754992490189996044) (lf 117110136283283)) (node (lf 134702322573477) (lf 117658683621454) (lf 1062968272603676742) (lf 134702322573477)) (node (lf 16309182611) (lf 9298023791147809767454) (lf 16309182611) (lf 16309182611)) (node (lf 131957100691630) (lf 738675560435449868) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 10551960982613777399830) (lf 1335350) (lf 8560081965106489327636) (lf 10551960982613777399830)) (node (lf 417835) (lf 138549069316126) (lf 417835) (lf 417835)) (node (lf 1117015867454570696) (lf 1117024657037197352) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9298276040563618382004) (lf 891802894427799588) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 972855593964519432) (lf 4630618117)) (node (lf 15772000427) (lf 94568939094056) (lf 7305739405685070168100) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 7822338320538517733428) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3440955) (lf 1062968268442927112) (lf 112710479093893)) (node (lf 1450033) (lf 5235040310) (lf 1062946276330995760) (lf 1450033)) (node (lf 8707854109071898132620) (lf 8855337961075482624028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 9298239987019668127816) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5838725143) (lf 3211625) (lf 9002686725987477143566) (lf 5838725143)) (node (lf 31339772796951) (lf 1080981565829988419) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510599237781) (lf 9150539910550412492830) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175145137) (lf 738675560569667598) (lf 16175145137) (lf 16175145137))) (node (node (lf 15033958558) (lf 14228414548) (lf 8707800032884510294036) (lf 15033958558)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 7822284272944942678060) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142806) (lf 1044926383417786406) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 6125057697579801018376) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 810742501865848876) (lf 9076689887159191650340) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 123159664394326) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 918844280247222326) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593105864873598982) (lf 3211591) (lf 6493992581253686394892) (lf 9961593105864873598982)) (node (lf 132503030849709) (lf 954868685058244672) (lf 972886383511781432) (lf 132503030849709)) (node (lf 44535523156041) (lf 7084324430306089467934) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 1008923970718318670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3825393673) (lf 3342711) (lf 8560117990604973473806) (lf 3825393673)) (node (lf 31339772813353) (lf 1135043453861691459) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248573974) (lf 918833285130780712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1108019665060905138) (lf 828747553519894548) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99517413499013) (lf 16912769148) (lf 6494001593950499291158) (lf 99517413499013)) (node (lf 16980091061) (lf 112161863598126) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 8265096202707324796972) (lf 8389369885) (lf 8389369885)) (node (lf 136905775325369) (lf 936849882931986459) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1122313) (lf 3309861) (lf 9002758780282980319240) (lf 1122313)) (node (lf 130303739076749) (lf 810743601377476654) (lf 8560081975002093977638) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 774704900767809564) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798663) (lf 7527172407557188288576) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3211601) (lf 792710504794947596) (lf 14161191059)) (node (lf 1089970077883973778) (lf 109956397858883) (lf 1107994367903711300) (lf 1089970077883973778)) (node (lf 132505178579145) (lf 8855247890182446678046) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 698140414741495816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 51129237020685) (lf 13087506460) (lf 8707538824106122330132) (lf 51129237020685)) (node (lf 8120705081) (lf 136349911810076) (lf 8120705081) (lf 8120705081)) (node (lf 9076770979996205891734) (lf 1080973869248479272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641320629) (lf 85222218039318) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88859811120685952352403462) (lf 918820090991370268) (lf 9002839852772854530070) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 131953475846196) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 8855301942174068244526) (lf 6376054815) (lf 6376054815)) (node (lf 8389566557) (lf 936857584546742342) (lf 8389566557) (lf 8389566557)))))) (node (node (node (node (node (lf 155653) (lf 139104597409980) (lf 1098987171132375110) (lf 155653)) (node (lf 1035923583015338118) (lf 1008892084880957468) (lf 972886381230080022) (lf 1035923583015338118)) (node (lf 106115691389105) (lf 13690830902) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827031) (lf 8855355985369596788782) (lf 1827031) (lf 1827031))) (node (node (lf 109960357789828) (lf 3309863) (lf 972874285662470152) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 864786790463569966) (lf 972878685722312742) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1080949679992406044) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 918839882334961728) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3473749) (lf 828739301813977100) (lf 1220629)) (node (lf 64325255864357) (lf 963882476215304259) (lf 127557845188676) (lf 64325255864357)) (node (lf 131955422757064) (lf 918821190502891550) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368016167084) (lf 85221278515208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85837127663780156267462668) (lf 1597480) (lf 7674584206371291693076) (lf 85837127663780156267462668)) (node (lf 16644513972) (lf 98966650126366) (lf 16644513972) (lf 16644513972)) (node (lf 136903762043093) (lf 1117004865827602472) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104933028053) (lf 118757323137046) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1597579) (lf 1729450434685173824) (lf 1108015258960576620) (lf 1597579)) (node (lf 57727112224777) (lf 918821190502998046) (lf 8707610890496253411364) (lf 57727112224777)) (node (lf 97926681115943860034904130) (lf 138551351017536) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 7822284277342989189172) (lf 942181) (lf 942181))) (node (node (lf 42333143932939) (lf 3424565) (lf 1098953083654275080) (lf 42333143932939)) (node (lf 105015240155303) (lf 900818892459933748) (lf 828759093023277104) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 9150395794262824747036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487591464) (lf 8855355999663247949896) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 810733704834072708) (lf 3375457) (lf 8707908114877520871436) (lf 810733704834072708)) (node (lf 134702591025317) (lf 138549404860494) (lf 1098997070293794896) (lf 134702591025317)) (node (lf 64327135043605) (lf 9298059819944828796958) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 891797947766325260) (lf 7584194641) (lf 7584194641))) (node (node (lf 12819095695) (lf 13087801408) (lf 8707691946493453205524) (lf 12819095695)) (node (lf 1548467) (lf 12885426216) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 810742494550982700) (lf 1007709) (lf 1007709)) (node (lf 66528440148023) (lf 1044925283906158628) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 7305577260705321746440) (lf 10000343173)) (node (lf 26941055131685) (lf 105564055535656) (lf 9002839860469435924516) (lf 26941055131685)) (node (lf 1035937878814244998) (lf 14227767374) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 1135006070466002996) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3375425) (lf 6051171644292049518604) (lf 918828891447050372)) (node (lf 62125695688745) (lf 123151745310774) (lf 1062968271127281712) (lf 62125695688745)) (node (lf 44535523106831) (lf 1116978477548552220) (lf 44535523106831) (lf 44535523106831)) (node (lf 13355992207901063725098) (lf 1135019264605536332) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 47832447049751) (lf 3195245) (lf 7305649321597894688782) (lf 47832447049751)) (node (lf 30239992635415) (lf 1117015863829921888) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109332) (lf 783720896249823272) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132506789224625) (lf 891797947900542990) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 417827) (lf 14362894422) (lf 9003056024455457079316) (lf 417827)) (node (lf 4094074909) (lf 11543363628) (lf 4094074909) (lf 4094074909)) (node (lf 999920077649821850) (lf 7896107278036934131756) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 66528440295481) (lf 828759096714264624) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 7674584199774221926408) (lf 9597689991)) (node (lf 130304007577771) (lf 94568939372588) (lf 9076734923155465437220) (lf 130304007577771)) (node (lf 128107132035271) (lf 136354475212896) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 963882476215304246) (lf 15906709733) (lf 15906709733))) (node (node (lf 95667109314694) (lf 3375437) (lf 972867688861040652) (lf 95667109314694)) (node (lf 131953275027628) (lf 1008911876090257472) (lf 1044953873154637880) (lf 131953275027628)) (node (lf 62128917192783) (lf 9297933719155262193694) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 9298240000213807661152) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 153935386165256) (lf 3219847) (lf 7674737325460087685134) (lf 153935386165256)) (node (lf 66524816023607) (lf 95667980976156) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415303) (lf 105557411676200) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867093) (lf 118757658886164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1026915284114751620) (lf 89620666974236) (lf 7305703369191469744150) (lf 1026915284114751620)) (node (lf 1564735) (lf 131953073193006) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9150395804158429397038) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 1062950677531951160) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023647) (lf 1062963871671484496) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1116978477548462108) (lf 9002947939163911618582) (lf 57727112241189)) (node (lf 12953559217) (lf 15033172022) (lf 12953559217) (lf 12953559217)) (node (lf 6510338129) (lf 1116988373153202222) (lf 6510338129) (lf 6510338129))) (node (node (lf 13422895236) (lf 3457325) (lf 828737102790721544) (lf 13422895236)) (node (lf 26941189349391) (lf 954858784151855150) (lf 891803990382641190) (lf 26941189349391)) (node (lf 13758980235) (lf 7527046286976412385308) (lf 13758980235) (lf 13758980235)) (node (lf 1892519) (lf 9150503900445091135552) (lf 1892519) (lf 1892519))) (node (node (lf 3557007381) (lf 3408215) (lf 8707691942095406694412) (lf 3557007381)) (node (lf 93091568025198314593337380) (lf 1080976073842098252) (lf 1062977062656868420) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1116979577059983390) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 1044920334828765192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103914386137229) (lf 11678277678) (lf 6494001592850987663380) (lf 103914386137229)) (node (lf 499763) (lf 112160789856286) (lf 499763) (lf 499763)) (node (lf 123709622493385) (lf 1080980466318344232) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905641074869) (lf 1107970730551590934) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1089541) (lf 3219847) (lf 6051171642093026263048) (lf 1089541)) (node (lf 57728185999369) (lf 963857187447791646) (lf 7305703376888051138596) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 117661166649416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 7527172400960118521908) (lf 942147) (lf 942147))) (node (node (lf 9887797112474035109892) (lf 3408183) (lf 8707754990291166740488) (lf 9887797112474035109892)) (node (lf 11879702671) (lf 1080962877555081268) (lf 8560118009296671146032) (lf 11879702671)) (node (lf 114912724082829) (lf 7379562406379015110684) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 1080973869248528456) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 9002677718788222386190) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 1080980466318344259) (lf 1099005866923688040) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 8855355976573503766558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584161841) (lf 1062926485121359884) (lf 7584161841) (lf 7584161841))) (node (node (lf 15100797085) (lf 13690830883) (lf 936830091722784788) (lf 15100797085)) (node (lf 1564843) (lf 14227767336) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 810742496161595436) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 792724804284579878) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074183301) (lf 3162383) (lf 6789077433839769534472) (lf 11074183301)) (node (lf 59926672416805) (lf 131952334995496) (lf 1044925280483311652) (lf 59926672416805)) (node (lf 44535120453701) (lf 16643981390) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 9150666023434607001652) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3547567) (lf 8707502790911056789516) (lf 1171471)) (node (lf 62126769446957) (lf 138549404860470) (lf 891813885987291192) (lf 62126769446957)) (node (lf 12322848423588720623686) (lf 9150666010240467468316) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1925323) (lf 9298113888429124780108) (lf 1925323) (lf 1925323))) (node (node (lf 963857191810515078) (lf 3178869) (lf 9076536752677232869390) (lf 963857191810515078)) (node (lf 93696104730989123407855654) (lf 1117024659922944112) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 954857684640038952) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679251) (lf 1062934733740933134) (lf 7852679251) (lf 7852679251))) (node (node (lf 1466531) (lf 15033983072) (lf 6789140491931134230550) (lf 1466531)) (node (lf 8389107741) (lf 131952938975276) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 7822338316140471222316) (lf 8389402717) (lf 8389402717)) (node (lf 8121032761) (lf 118759068229680) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 9002749773083725561864) (lf 10134610055)) (node (lf 97318390243469) (lf 1008900880973979692) (lf 8707908128071660404772) (lf 97318390243469)) (node (lf 128106595147913) (lf 138555109113976) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 131948912164918) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3490125) (lf 6494001588452941152268) (lf 1204243)) (node (lf 1466419) (lf 1116998271643877440) (lf 9003056044246666379320) (lf 1466419)) (node (lf 62128917192777) (lf 783713201815928862) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900154029) (lf 90170356359204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 253979) (lf 3506557) (lf 9076861011850404134926) (lf 253979)) (node (lf 35737953542185) (lf 109961632350236) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 136347495350312) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 1098963531162615828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25841275035655) (lf 783712101566103580) (lf 9076590800270807924758) (lf 25841275035655)) (node (lf 4228309039) (lf 105565196386356) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 918829986595913774) (lf 14832738461) (lf 14832738461)) (node (lf 1121531562716496056) (lf 108859906113604) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1335429) (lf 8389599297) (lf 129756868862060) (lf 1335429)) (node (lf 31338833174537) (lf 774708756708950046) (lf 9076861016248450646038) (lf 31338833174537)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 9298276001523035996206) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476770955) (lf 3457327) (lf 8560117987306438590472) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 1080959575597277230) (lf 8560226090190170095654) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 7527055294175667142684) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 8855392024062220468288) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3539287) (lf 7674737324360576057356) (lf 46732801187861)) (node (lf 101716973740197) (lf 1135019269370642508) (lf 8707800060372300988486) (lf 101716973740197)) (node (lf 14295916691) (lf 864777995108745246) (lf 14295916691) (lf 14295916691)) (node (lf 1974447) (lf 698136016963354636) (lf 1974447) (lf 1974447))) (node (node (lf 34636696838159) (lf 12080144436) (lf 6789194534027151147028) (lf 34636696838159)) (node (lf 516139) (lf 123155906297886) (lf 516139) (lf 516139)) (node (lf 1008925627905638600) (lf 1080981565829988392) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 134705544077493) (lf 90170355908644) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 639585918440816648) (lf 4630585349)) (node (lf 7181033515) (lf 1116979577060089886) (lf 8707655926492527198244) (lf 7181033515)) (node (lf 47834057990151) (lf 138551887888456) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 8855337974269622157364) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3522871) (lf 8707800026287440527368) (lf 112710479093899)) (node (lf 11745419407) (lf 1135006073083625524) (lf 891809487940780080) (lf 11745419407)) (node (lf 1062970472298815690) (lf 9150449837458353291292) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063176) (lf 9298113886230101524552) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3691175955) (lf 3195235) (lf 6789077437138304417806) (lf 3691175955)) (node (lf 9002857884217955877012) (lf 1135023662652096579) (lf 1108019663248212084) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 1080950779504345118) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177937) (lf 698139315632504846) (lf 16175177937) (lf 16175177937))) (node (node (lf 15033680028) (lf 1335374) (lf 972886381095862292) (lf 15033680028)) (node (lf 1400987) (lf 16643981352) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1116987273641377836) (lf 1810635) (lf 1810635)) (node (lf 136905775440087) (lf 891803996086911014) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 972859992011096072) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 138546787147816) (lf 8560181053094384680996) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 131955623329876) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 1080969471201902646) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961448981879698046982) (lf 3293509) (lf 6789077436038792790028) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 918839882200670272) (lf 1062950674377506872) (lf 11216124826914795126824)) (node (lf 12322848423588720590862) (lf 1116979577059868702) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930637) (lf 1080980466318344270) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963857191810515078) (lf 3162487) (lf 6789194530728616263694) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 1135039055815114819) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12617996332616565440534) (lf 1080959575597105192) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 738675560972320788) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 16644333688) (lf 972867689532129302) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 11677384750) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 9150503889449974857772) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554745) (lf 1107982275759226928) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 972868788104249352) (lf 13355901063)) (node (lf 130304007577741) (lf 1116987273641484332) (lf 7305703377987562766374) (lf 130304007577741)) (node (lf 128107668906121) (lf 711654508266242076) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986815079) (lf 1008923970718318646) (lf 7986815079) (lf 7986815079))) (node (node (lf 5570224147) (lf 3457359) (lf 8560036924712169029644) (lf 5570224147)) (node (lf 12148170899) (lf 1135012667535679552) (lf 1044943972181000260) (lf 12148170899)) (node (lf 12396716473473078771784) (lf 7084360459103108497438) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091597) (lf 698134917183275016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269899) (lf 3342721) (lf 6789077440436839301140) (lf 1269899)) (node (lf 66524279119913) (lf 117658213859356) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571270) (lf 918844280247222312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187076642734132) (lf 747682760361295894) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88858040197222780681601030) (lf 85766403702812) (lf 972878684648570902) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 116560312827956) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 1116988373153005614) (lf 6510338127) (lf 6510338127)) (node (lf 1007723) (lf 129752774836292) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335431) (lf 8121098337) (lf 1108013062084804712) (lf 1335431)) (node (lf 26940786647049) (lf 810734798842003486) (lf 7305658340891777351716) (lf 26940786647049)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 1116991671687888948) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624500363) (lf 3244337) (lf 936823494653018120) (lf 13624500363)) (node (lf 11142112670088899641358) (lf 1135014320159031342) (lf 1098997067475222566) (lf 11142112670088899641358)) (node (lf 59928820162573) (lf 810733698457960476) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820872) (lf 9150666030031676768320) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 99516339626117) (lf 3473755) (lf 972891878117212172) (lf 99516339626117)) (node (lf 134702322573461) (lf 117653516173379) (lf 1098997069622706246) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 7527172388865490616350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 747682759690207244) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399822) (lf 548918) (lf 9002803822876323872788) (lf 10551960982613777399822)) (node (lf 417819) (lf 11543085096) (lf 417819) (lf 417819)) (node (lf 1117015867454554312) (lf 1135039055815114792) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9150688575524852891828) (lf 936838887815544859) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 8559928836122088685576) (lf 2483200005)) (node (lf 11745452171) (lf 94562496643112) (lf 7674674287159932289060) (lf 11745452171)) (node (lf 118210990497927) (lf 123158993305676) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 8265060178308352278580) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3473723) (lf 1098997065461956616) (lf 112711552835717)) (node (lf 26941189365801) (lf 116553870237750) (lf 7674737344151785357360) (lf 26941189365801)) (node (lf 1062970472097464460) (lf 7822338307344378200092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1117024664621465800) (lf 9298276015816687157320) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5838921751) (lf 3228009) (lf 6125057700878335901710) (lf 5838921751)) (node (lf 34638441930775) (lf 1117010363385823299) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704738771093) (lf 8265105202209998159902) (lf 134704738771093) (lf 134704738771093)) (node (lf 16174948529) (lf 747682759824424974) (lf 16174948529) (lf 16174948529))) (node (node (lf 15033958556) (lf 14227767363) (lf 9002947938064399990804) (lf 15033958556)) (node (lf 4362575917) (lf 11543167020) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 8855301941074556616748) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 1062940781927301158) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 6493992579054663139336) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 864785697394393132) (lf 972891879727824932) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 109956397858870) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 3227975) (lf 6789140486433576091660) (lf 96217938911371)) (node (lf 132504104607919) (lf 954868679756505152) (lf 9002902921859335503928) (lf 132504104607919)) (node (lf 53331750412365) (lf 7379472335485979164702) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 1117024657037197390) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825377289) (lf 3424633) (lf 9002839848374808018958) (lf 3825377289)) (node (lf 3825655861) (lf 1135043458626453624) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 954862082686615592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 85222083821588) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 16912449603) (lf 6789149499130388987926) (lf 125906229502117)) (node (lf 12684992669) (lf 11677581358) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 8855392013067104190508) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 936849887965347896) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2751537157) (lf 3326245) (lf 6789194527430081380360) (lf 2751537157)) (node (lf 6936768500368374268044) (lf 810743594935025710) (lf 8707655927592038826022) (lf 6936768500368374268044)) (node (lf 1044953874296258696) (lf 810733698323644444) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798631) (lf 900825483825446976) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3244369) (lf 972874285930905612) (lf 12013723795)) (node (lf 1482805) (lf 1080973874818842696) (lf 118761215098948) (lf 1482805)) (node (lf 132506252353741) (lf 9150395795362336374814) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 738675560167014408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478020865789331144716) (lf 10940039198) (lf 6125057704176870785044) (lf 10478020865789331144716)) (node (lf 8120639529) (lf 138548935098396) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 1117002666804314152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576213) (lf 891797948437413910) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95668720124038) (lf 85767142006812) (lf 936831191234412566) (lf 95668720124038)) (node (lf 1564831) (lf 136351522422836) (lf 1564831) (lf 1564831)) (node (lf 6375989279) (lf 9150449847353957941294) (lf 6375989279) (lf 6375989279)) (node (lf 8389500989) (lf 118760544624710) (lf 8389500989) (lf 8389500989)))))) (node (node (node (node (node (lf 90119) (lf 139104597278908) (lf 1107994370387132486) (lf 90119)) (node (lf 26940786663461) (lf 1080953531236483100) (lf 972891878788300822) (lf 26940786663461)) (node (lf 12953575609) (lf 639030) (lf 12953575609) (lf 12953575609)) (node (lf 14967038111) (lf 9150503890549486485550) (lf 14967038111) (lf 14967038111))) (node (node (lf 109960357789828) (lf 3326247) (lf 8560081958509419560968) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 918829986596020270) (lf 8560118003799113007142) (lf 8707709976289488437388)) (node (lf 7181295691) (lf 6641602571436743295004) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 7822338327135587500096) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946329107) (lf 3490133) (lf 7674674273965792755724) (lf 1946329107)) (node (lf 64325255864341) (lf 1008918473160097859) (lf 129756868476996) (lf 64325255864341)) (node (lf 131956429430988) (lf 86866653528094) (lf 131956429430988) (lf 131956429430988)) (node (lf 8855504637150434525356) (lf 891797947497889800) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10537312397) (lf 11544059948) (lf 972867689397911572) (lf 10537312397)) (node (lf 16644571321) (lf 10603642910) (lf 16644571321) (lf 16644571321)) (node (lf 123709622509769) (lf 1135019264605519912) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104933028021) (lf 1044920335768289302) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1335443) (lf 3162371) (lf 6493884492663606050824) (lf 1335443)) (node (lf 31339370061833) (lf 86866653634590) (lf 9002758795676143108132) (lf 31339370061833)) (node (lf 97926090784102505085681668) (lf 112163608428616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 8855301945472603127860) (lf 827427) (lf 827427))) (node (node (lf 24740957888517) (lf 3506485) (lf 7674737322161552801800) (lf 24740957888517)) (node (lf 97318524477583) (lf 918833285130903604) (lf 7305739412282139934768) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 9297969746852769595420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205353373736) (lf 9150503904843137646664) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 954848892909928580) (lf 3408225) (lf 9003056020057410568204) (lf 954848892909928580)) (node (lf 134702591025301) (lf 138546787237955) (lf 8707908152260916215888) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 918821190637289502) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584194609) (lf 936833944040112140) (lf 7584194609) (lf 7584194609))) (node (node (lf 105014031999119) (lf 13423108168) (lf 9002839851673342902292) (lf 105014031999119)) (node (lf 1548459) (lf 13422362664) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 7084360466799689891884) (lf 778323) (lf 778323)) (node (lf 65428660084791) (lf 1062939682415673380) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 7674512142180183867400) (lf 11074084997)) (node (lf 24741897609229) (lf 112163272884264) (lf 891802890871013412) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 14362001486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 8265096207105371308084) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707914) (lf 3408193) (lf 6789041407241773760524) (lf 918828892453707914)) (node (lf 62126769446959) (lf 131952334995510) (lf 1098997068146311216) (lf 62126769446959)) (node (lf 52232238784527) (lf 1134992876326469660) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941739) (lf 8265096220299510841420) (lf 1941739) (lf 1941739))) (node (node (lf 118208171532435) (lf 3244397) (lf 7674584203072756809742) (lf 118208171532435)) (node (lf 34638307581975) (lf 1117015860944044099) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 864785690750451752) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085497268139327664) (lf 936833944174329870) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1351843) (lf 15033172003) (lf 9076861015148939018260) (lf 1351843)) (node (lf 8389107765) (lf 116559775957036) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 8265042159511796252716) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 96767425675312) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 972867688592605192) (lf 10134560903)) (node (lf 130303739125925) (lf 94563235029036) (lf 1044953871812460580) (lf 130303739125925)) (node (lf 114912455614601) (lf 138553498501216) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 1080976068271767606) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988618) (lf 3391821) (lf 8560027917512914272268) (lf 95668115988618)) (node (lf 1080969475564880044) (lf 1080969474624847936) (lf 1062968271664152632) (lf 1080969475564880044)) (node (lf 53331750395977) (lf 6641611579735509680158) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 9298276029010826690656) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 153935386148872) (lf 3375485) (lf 972886380693209102) (lf 153935386148872)) (node (lf 3825655849) (lf 98966515908636) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 109955995058216) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867061) (lf 118757188919316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1026919682161262724) (lf 85766403588124) (lf 972874286601994262) (lf 1026919682161262724)) (node (lf 4362592311) (lf 136351119769646) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 9297969756748374245422) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 1098979474550980664) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1106053) (lf 16510599358) (lf 1098992668690514000) (lf 1106053)) (node (lf 31339370061863) (lf 1134996726765027356) (lf 1044953870872936470) (lf 31339370061863)) (node (lf 12953526449) (lf 16107044918) (lf 12953526449) (lf 12953526449)) (node (lf 6510321745) (lf 8855392014166615818286) (lf 6510321745) (lf 6510321745))) (node (node (lf 1138699) (lf 3506477) (lf 7305739390291907379208) (lf 1138699)) (node (lf 26941189316623) (lf 963865983540813870) (lf 118758396428326) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 9150359765465805717532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 9298077853035035983936) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704491029) (lf 3424599) (lf 118756651597836) (lf 5704491029)) (node (lf 93091568025198314593337364) (lf 1117004865827602499) (lf 1108015258624950340) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1134993975837900830) (lf 5839167571) (lf 5839167571)) (node (lf 1974507) (lf 1062934733338279944) (lf 1974507) (lf 1974507))) (node (node (lf 121506572181645) (lf 11677491246) (lf 6789149498030877360148) (lf 121506572181645)) (node (lf 499755) (lf 10603839518) (lf 499755) (lf 499755)) (node (lf 136904298930389) (lf 1117009263874179112) (lf 136904298930389) (lf 136904298930389)) (node (lf 139104664461525) (lf 747687708499165220) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 872488965) (lf 3293443) (lf 6124958618387998687240) (lf 872488965)) (node (lf 1400875) (lf 1008895937332641822) (lf 7674638258362913259556) (lf 1400875)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 900818886755680308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797121270128132100) (lf 3424567) (lf 9002902895471056437256) (lf 9887797121270128132100)) (node (lf 11745452199) (lf 1080962874132160564) (lf 8707691961886615994416) (lf 11745452199)) (node (lf 130305886871693) (lf 7527136358968959959068) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 1117002666804363336) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087519248516) (lf 3514795) (lf 6051207674188580175886) (lf 954862087519248516)) (node (lf 9002857885867424759972) (lf 1117009266760155220) (lf 1108013066178445416) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 9150503881753393463326) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 1062934733606715404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15101075615) (lf 13691543628) (lf 118757188468756) (lf 15101075615)) (node (lf 1564827) (lf 14362001448) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 7822230229749414133804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538391) (lf 828753601303609382) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 738671712145571973) (lf 3211535) (lf 675614715459846152) (lf 738671712145571973)) (node (lf 59926672416781) (lf 131954482479144) (lf 1062939679261229092) (lf 59926672416781)) (node (lf 57729259987013) (lf 16912449614) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 9298239976024551850036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794827) (lf 3178821) (lf 6789068428839538032652) (lf 43432789794827)) (node (lf 62126769446953) (lf 138546787147830) (lf 936849882932084792) (lf 62126769446953)) (node (lf 100948774286038799349235726) (lf 9298239962830412316700) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925291) (lf 9150666036628746534988) (lf 1925291) (lf 1925291))) (node (node (lf 117658348609682) (lf 3195253) (lf 6494001589552452780046) (lf 117658348609682)) (node (lf 93696104730989123407855638) (lf 1117024657037197379) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1080958476085461032) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577896691) (lf 1098963530759962638) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 16107462768) (lf 738672806824542230) (lf 1351717)) (node (lf 12953559221) (lf 136350985551916) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 7896125292435443646508) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164280) (lf 1044931880975925296) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 6494001586253917896712) (lf 11208351879)) (node (lf 130304007577765) (lf 1080958479508570156) (lf 9003056033251550101540) (lf 130304007577765)) (node (lf 128107668971721) (lf 6346391615862070296604) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 136347495546934) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3539277) (lf 7305658327697637818380) (lf 1543675923)) (node (lf 3691421747) (lf 1116998268757762112) (lf 9076861034940148318264) (lf 3691421747)) (node (lf 101553901350691461298487368) (lf 8855220868584682405918) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104396091621) (lf 96767426125872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286299) (lf 3539325) (lf 6051207677487115059220) (lf 1286299)) (node (lf 4362543157) (lf 112160655638556) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 138546787041320) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582389300) (lf 1107970730417373204) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 56628003282983) (lf 810737553593761820) (lf 828744799372115990) (lf 56628003282983)) (node (lf 4228309023) (lf 109963242962996) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 95662746550318) (lf 16980353181) (lf 16980353181)) (node (lf 1121530463204868280) (lf 114359611818052) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1597573) (lf 8389533793) (lf 134154915053595) (lf 1597573)) (node (lf 57728185999399) (lf 878296495940796446) (lf 6494001601647080685604) (lf 57728185999399)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 864790088797044788) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624254603) (lf 3506479) (lf 8707691939896383438856) (lf 13624254603)) (node (lf 11142112670088899674150) (lf 1116988373153112110) (lf 8707800042780114944038) (lf 11142112670088899674150)) (node (lf 51132727140421) (lf 783712102304301084) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642313) (lf 8855446067257749012544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626131) (lf 3359067) (lf 972886380558991372) (lf 99516339626131)) (node (lf 101716973740181) (lf 116553870327875) (lf 9002947965552190685254) (lf 101716973740181)) (node (lf 16309215443) (lf 8855301933377975222302) (lf 16309215443) (lf 16309215443)) (node (lf 1925295) (lf 698139315498287116) (lf 1925295) (lf 1925295))) (node (node (lf 10551816850382935736334) (lf 13087703092) (lf 7674638249566820237332) (lf 10551816850382935736334)) (node (lf 516123) (lf 131951999451166) (lf 516123) (lf 516123)) (node (lf 1117015867454570708) (lf 1117010363385823272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9298276040563618513108) (lf 891802890870751259) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7305550239107557474312) (lf 1409392645)) (node (lf 11745468587) (lf 1134996726899245086) (lf 9002803831672416895012) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 13690847308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 9298059832039456702516) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3359035) (lf 9002947931467330224136) (lf 112711552835723)) (node (lf 12819226767) (lf 105564055535670) (lf 936845484885573680) (lf 12819226767)) (node (lf 990906280989769868) (lf 7527172387765978988572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117024664621465828) (lf 8855401035659521736776) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2080563207) (lf 3309923) (lf 7305586271203111387150) (lf 2080563207)) (node (lf 9002857885867424645268) (lf 1008923970718318659) (lf 9076861061328427384936) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 1116979577060179998) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175177905) (lf 698140415144149006) (lf 16175177905) (lf 16175177905))) (node (node (lf 123158188507292) (lf 639043) (lf 9002902902068126203924) (lf 123158188507292)) (node (lf 855787295240175770) (lf 16912449576) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 7379562415175108132908) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 936839992360697894) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 8559964864919107715080) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 783720904101576748) (lf 8707755005684329529380) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 136353669906516) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1116998268757737526) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961593097067773902854) (lf 3342661) (lf 972859992279531532) (lf 9961593097067773902854)) (node (lf 11216124835161333678120) (lf 105564055650368) (lf 1098979471933341752) (lf 11216124835161333678120)) (node (lf 12322848423038629232654) (lf 1134993975837786142) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930605) (lf 1117009263874179150) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675913) (lf 3252619) (lf 8560081961807954444302) (lf 1543675913)) (node (lf 1515577) (lf 1135039060579942512) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 98959670804520) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 747682760227078164) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 16643981379) (lf 8560027923010472411158) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 105564793733166) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 9298077842039919706156) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456473) (lf 101165472186424) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 8560036922513145774088) (lf 13356032135)) (node (lf 103915460010125) (lf 1135001675037114412) (lf 7674638259462424887334) (lf 103915460010125)) (node (lf 1044953874766045382) (lf 8855148809891132719132) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7047274567) (lf 1117024657037197366) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3539279) (lf 8707610877302113878028) (lf 10134659219)) (node (lf 16308936883) (lf 1135014321366990912) (lf 1062958370958917700) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 810734799580200990) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 698136016694919176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286173) (lf 10940022812) (lf 7674521155976508391444) (lf 1286173)) (node (lf 8120639541) (lf 123155772080156) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 963880277192015912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 792718756635082774) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811084653856798556166) (lf 864780749122306076) (lf 8560117995003019984918) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 117659824472116) (lf 1581247) (lf 1581247)) (node (lf 6510338079) (lf 1135002771930923054) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 134150821412932) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 8121098305) (lf 1099008061853302892) (lf 1597575)) (node (lf 57727649128485) (lf 89620801306654) (lf 7674593222366639472676) (lf 57727649128485)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 1135006070465806388) (lf 15101272273) (lf 15101272273))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 118756383162376) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 98966985687092) (lf 8707908129171172032550) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 7379508363183486566428) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820840) (lf 9298239982621621616704) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 117108525670533) (lf 3490139) (lf 8560226075896518934540) (lf 117108525670533)) (node (lf 103916265447589) (lf 123156241842254) (lf 9076861042636729712710) (lf 103916265447589)) (node (lf 1744981) (lf 900806792127774750) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 792718755963994124) (lf 7584194665) (lf 7584194665))) (node (node (lf 86441664369572064459407374) (lf 1597494) (lf 7305739396888977145876) (lf 86441664369572064459407374)) (node (lf 1007667) (lf 11677319208) (lf 1007667) (lf 1007667)) (node (lf 778333) (lf 1135043453861691432) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 936838892849070116) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 8707502788712033533960) (lf 4630683653)) (node (lf 15772016811) (lf 98966985670696) (lf 972878685588095012) (lf 15772016811)) (node (lf 127007083520135) (lf 131955086458956) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892547) (lf 8855355988668131672116) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3506491) (lf 1108004264716713992) (lf 112711552966797)) (node (lf 35737416622125) (lf 117658683621430) (lf 972886382974910512) (lf 35737416622125)) (node (lf 1062970472298815628) (lf 9298077833243826683932) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1117024664621449416) (lf 954875276826361932) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 30238650327059) (lf 3309929) (lf 6493992582353198022670) (lf 30238650327059)) (node (lf 31339772698647) (lf 1135024764781297750) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 9150666011339979096094) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 132507057856721) (lf 792718756098211854) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 14228676692) (lf 1044953870738718740) (lf 303139)) (node (lf 4362575901) (lf 105564659515436) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 9150449846254446313516) (lf 1728715) (lf 1728715)) (node (lf 8121147509) (lf 1098969578946330662) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 6789140484234552836104) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 864785690951942188) (lf 8560226089090658467876) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 136353804124246) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 963880277192015926) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3293511) (lf 738667309266403340) (lf 96217938911367)) (node (lf 132504104607917) (lf 963875884313002048) (lf 972891881070002232) (lf 132504104607917)) (node (lf 62127843434573) (lf 7527046288075924013086) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 1135039055815114830) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1261038683465875464) (lf 3449251) (lf 891790796243107854) (lf 1261038683465875464)) (node (lf 66524279136309) (lf 86871887822876) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 1080962874132037672) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 891797948303196180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125905692565637) (lf 16913031292) (lf 972868789043773462) (lf 125905692565637)) (node (lf 16980091053) (lf 116559910174766) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 9150666019036560490540) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 936849885817864248) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4899282953) (lf 3162407) (lf 792708305771692040) (lf 4899282953)) (node (lf 8707709976289488486564) (lf 95668450803758) (lf 9002803832771928522790) (lf 8707709976289488486564)) (node (lf 8560262142083443769480) (lf 900805692213231644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 7822320312737077985344) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3375445) (lf 8560081960708442816524) (lf 14161207443)) (node (lf 29140480991253) (lf 1135017070347386952) (lf 1044949469739221060) (lf 29140480991253)) (node (lf 132506252353737) (lf 9297969747952281223198) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307497500845) (lf 747682759421771784) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164980977407000588) (lf 10603749406) (lf 6493992585651732906004) (lf 10478164980977407000588)) (node (lf 136902151184565) (lf 10603528222) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 1135017065582231592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 936833944711200790) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 126455515504802) (lf 954852741669879836) (lf 118757322686486) (lf 126455515504802)) (node (lf 1581121) (lf 138550545711156) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 9298023799943902789678) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 118760544362566) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 548871) (lf 139104060407996) (lf 118761215713360) (lf 548871)) (node (lf 31338833174565) (lf 1080949679992627228) (lf 8560226081394077073430) (lf 31338833174565)) (node (lf 12953575601) (lf 14227767350) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 9298077843139431333934) (lf 1826975) (lf 1826975))) (node (node (lf 109960357789828) (lf 3375405) (lf 8707655911099364409352) (lf 109960357789828)) (node (lf 1433647) (lf 918841538044854318) (lf 8707691956389057855526) (lf 1433647)) (node (lf 5302214667) (lf 774704901438930972) (lf 5302214667) (lf 5302214667)) (node (lf 2023655) (lf 8265060184905422045248) (lf 2023655) (lf 2023655))) (node (node (lf 29139004465171) (lf 3539285) (lf 972878683977482252) (lf 29139004465171)) (node (lf 64324987297813) (lf 1080976071694614604) (lf 134154915053636) (lf 64324987297813)) (node (lf 131956429430984) (lf 1008893184392478750) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007368015970476) (lf 936833943771676680) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12684861589) (lf 11543273516) (lf 8560027921910960783380) (lf 12684861589)) (node (lf 136352328261812) (lf 105563719991326) (lf 136352328261812) (lf 136352328261812)) (node (lf 136904298930391) (lf 123151745400872) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641205973) (lf 1062934734277804054) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1597587) (lf 3187075) (lf 972854494452875272) (lf 1597587)) (node (lf 57728186064937) (lf 954849988058832926) (lf 6789194542823244169252) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 13422411848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 9150449850652492824628) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3522869) (lf 972886380290555912) (lf 42334217805837)) (node (lf 11879702695) (lf 98961281540148) (lf 7674674293757002055728) (lf 11879702695)) (node (lf 100344827939109294114897932) (lf 85767141900316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 9298077857433082495048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087519248530) (lf 3440993) (lf 9076861010750892507148) (lf 954862087519248530)) (node (lf 134702859460757) (lf 963886874261880899) (lf 9076861048134287851600) (lf 134702859460757)) (node (lf 12544200348022960848916) (lf 7822338308443889827870) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722499121) (lf 118757658820620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191210140077751713934) (lf 13422362691) (lf 9076626827968315326484) (lf 8191210140077751713934)) (node (lf 1548443) (lf 13690830888) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 7379508371979579588652) (lf 778315) (lf 778315)) (node (lf 13798705064518622167126) (lf 1098968479434702884) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 972858892499451912) (lf 10000375941)) (node (lf 59926403964965) (lf 116559171977256) (lf 936838887815807012) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 15033172046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 8855392017465150701620) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3440961) (lf 7305550241306580729868) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 131948912074806) (lf 1108004267401068592) (lf 35737416605737)) (node (lf 43435743043599) (lf 8855392004271011168284) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 8855392030659290234956) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 3285391) (lf 972867688995258382) (lf 118208171532423)) (node (lf 65424633159703) (lf 1135030262339436640) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716052) (lf 900814488306286632) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1990771) (lf 118757658837006) (lf 1990771) (lf 1990771))) (node (node (lf 1368227) (lf 15033720928) (lf 6125057705276382412822) (lf 1368227)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 8855337969871575646252) (lf 6510321749) (lf 6510321749)) (node (lf 8121131065) (lf 891809493645049904) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8560027915313891016712) (lf 11208302727)) (node (lf 130303739125901) (lf 107213927071788) (lf 1062968270321975332) (lf 130303739125901)) (node (lf 128107668906183) (lf 136355548954736) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 1135019264605519926) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988614) (lf 3440973) (lf 8707601870102859120652) (lf 95668115988614)) (node (lf 131954281685166) (lf 1080969471201927232) (lf 1098997068683182136) (lf 131954281685166)) (node (lf 62127843418185) (lf 783713200205316126) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 9298276037806919712880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269787) (lf 3391869) (lf 1044953870336065550) (lf 1269787)) (node (lf 66524279136297) (lf 10469425180) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 112155286749224) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528305913909) (lf 1044920335634071572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368103) (lf 774708756574732316) (lf 8560081966206000955414) (lf 1368103)) (node (lf 4362592303) (lf 138550143057966) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 864786790262161454) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521802424) (lf 1107986673805738040) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1138821) (lf 8389599345) (lf 1107999867945271376) (lf 1138821)) (node (lf 26940786663433) (lf 1134992876326379548) (lf 1062968269382451222) (lf 26940786663433)) (node (lf 869299194305118384) (lf 16643981366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457348688) (lf 9150539919346505515054) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 3359023) (lf 7674674271766769500168) (lf 1006739467)) (node (lf 25841409253391) (lf 1008901984982138926) (lf 8560181054193896308774) (lf 25841409253391)) (node (lf 1679437) (lf 6641611578635998052380) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1080969471202017344) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 3473751) (lf 1044912086343778316) (lf 5704687637)) (node (lf 93091568025196665124454420) (lf 1135019267223158860) (lf 972891882009526342) (lf 93091568025196665124454420)) (node (lf 7718232147) (lf 7379562407478526738462) (lf 7718232147) (lf 7718232147)) (node (lf 1974503) (lf 1098963530357309448) (lf 1974503) (lf 1974503))) (node (node (lf 8117414155484147122316) (lf 13087653934) (lf 972868788909555732) (lf 8117414155484147122316)) (node (lf 1007677) (lf 116558836432926) (lf 1007677) (lf 1007677)) (node (lf 136903762026697) (lf 1135023662652096552) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104664461493) (lf 792723704772952100) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 6493893499862860808200) (lf 1409359877)) (node (lf 3154485291) (lf 1008893184392585246) (lf 972874287541518372) (lf 3154485291)) (node (lf 47834058006599) (lf 131954818023496) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 7822320306140008218676) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121271134789636) (lf 3473719) (lf 972891877848776712) (lf 9887797121271134789636)) (node (lf 11745452175) (lf 1116991674574110772) (lf 9002839867066505691184) (lf 11745452175)) (node (lf 130306960662733) (lf 864776895597117468) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 1135017065582280776) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3539297) (lf 6124994650483552600078) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1117009263874179139) (lf 1099008065946943596) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 9298077834343338311710) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7583965233) (lf 1098963530625744908) (lf 7583965233) (lf 7583965233))) (node (node (lf 15101075613) (lf 13690830915) (lf 1062930883168206868) (lf 15101075613)) (node (lf 1466539) (lf 15033172008) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 8264952087519248678956) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 828753599156125734) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 3244303) (lf 7305586267904576503816) (lf 1105927)) (node (lf 33538124849165) (lf 136352529055784) (lf 7674737337554715590692) (lf 33538124849165)) (node (lf 40136939708425) (lf 117661971955796) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 918839882200645686) (lf 1876069) (lf 1876069))) (node (node (lf 43433863536651) (lf 3195205) (lf 972858892767887372) (lf 43433863536651)) (node (lf 11215908654132681343016) (lf 900825489529700416) (lf 118759604387896) (lf 11215908654132681343016)) (node (lf 12322785372643846045710) (lf 774706000279437342) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15772246187) (lf 9298239989218691383372) (lf 15772246187) (lf 15772246187))) (node (node (lf 117657878806662) (lf 3277173) (lf 6789149494732342476814) (lf 117657878806662)) (node (lf 93696104703966975552176150) (lf 1117024662070427760) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1135001672419213352) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1107970730014720014) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078370853) (lf 16107044931) (lf 7305649325995941199894) (lf 29140078370853)) (node (lf 12953559213) (lf 138550008840236) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 8265060173910305767468) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554793) (lf 1062946279485440048) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 6789149491433807593480) (lf 13355835527)) (node (lf 103915728511117) (lf 1080971124496269356) (lf 9076861023945032040484) (lf 103915728511117)) (node (lf 119311039013001) (lf 6420178592157042720796) (lf 119311039013001) (lf 119311039013001)) (node (lf 1099008067021611172) (lf 138546787237942) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 3422724115) (lf 3359055) (lf 7674593209172499939340) (lf 3422724115)) (node (lf 3557187603) (lf 1116999922857476160) (lf 936857579513495620) (lf 3557187603)) (node (lf 12396644407632502292552) (lf 9150368773764572102686) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057823949) (lf 129752774959212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1302683) (lf 3383707) (lf 6124994653782087483412) (lf 1302683)) (node (lf 66524816023605) (lf 10469621788) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 900825483422728232) (lf 135804653068487) (lf 135804653068487)) (node (lf 112434676557187077582258228) (lf 738675561106538518) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 30239724199943) (lf 810733699330375708) (lf 7305739397988488773654) (lf 30239724199943)) (node (lf 4228243487) (lf 112162266251316) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 954858784151748654) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 14496784452) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138823) (lf 8389533761) (lf 1062977065811017832) (lf 1138823)) (node (lf 57727112241161) (lf 783713201077731358) (lf 6789149506826970382372) (lf 57727112241161)) (node (lf 680003) (lf 12885540928) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 98961281433652) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476787339) (lf 3522863) (lf 9002839845076273135624) (lf 11476787339)) (node (lf 11142049619144025096206) (lf 1135002774548742190) (lf 1044953871946678310) (lf 11142049619144025096206)) (node (lf 59928820162629) (lf 8855220867485170778140) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 9150593972437638709312) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670547) (lf 3391835) (lf 8560181039900245147660) (lf 117108525670547)) (node (lf 134702591025331) (lf 117653516173347) (lf 1044953874094161990) (lf 134702591025331)) (node (lf 14430134419) (lf 9150449838557864919070) (lf 14430134419) (lf 14430134419)) (node (lf 1892527) (lf 698140415009931276) (lf 1892527) (lf 1892527))) (node (node (lf 10551960965571011592206) (lf 442403) (lf 972874286467776532) (lf 10551960965571011592206)) (node (lf 1007679) (lf 136350046027806) (lf 1007679) (lf 1007679)) (node (lf 1117012018962530504) (lf 1080987063388209192) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 9298276040563618513076) (lf 891802896575283236) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 7674485120582419595272) (lf 2483134469)) (node (lf 11611234443) (lf 1134993975838007326) (lf 828752495953510436) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 116561923440716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 918833285265195060) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3391803) (lf 1044953869933412360) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 112155286855734) (lf 118759067516976) (lf 7010555477762724118670)) (node (lf 1062963875027697804) (lf 7822320292945868685340) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080992019110461640) (lf 9298122893429356281928) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3691241495) (lf 3178857) (lf 972859992413749262) (lf 3691241495)) (node (lf 31339772796967) (lf 1080981569252753494) (lf 9076897092324469669996) (lf 31339772796967)) (node (lf 134705007239381) (lf 8855392005370522796062) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175145169) (lf 675618017685717006) (lf 16175145169) (lf 16175145169))) (node (node (lf 123158188507292) (lf 1597518) (lf 8560226080294565445652) (lf 123158188507292)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 7527136367765052981292) (lf 1827027) (lf 1827027)) (node (lf 16577781975) (lf 118758397141030) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 8707538817509052563464) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 878297596391964716) (lf 9002902910864219226148) (lf 90673421184014633310388236)) (node (lf 57729796874309) (lf 138552693194836) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1135012667535654966) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961593105863866925062) (lf 3162439) (lf 6125057699778824273932) (lf 9961593105863866925062)) (node (lf 106114751783085) (lf 105558351306816) (lf 7674737348549831868472) (lf 106114751783085)) (node (lf 1712209) (lf 6641602572536254922782) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 1135023662652096590) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825393685) (lf 3309943) (lf 972878684111699982) (lf 3825393685)) (node (lf 35737953558581) (lf 1135043456478969976) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419007622332438) (lf 864790088797028392) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16309182643) (lf 792718756500865044) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 16644595832) (lf 8707601875600417259542) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 109962840309806) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 1116987273641574444) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456441) (lf 891813891691561016) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 8707610875103090622472) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1135014320024813612) (lf 972874287675736102) (lf 130304812884133)) (node (lf 972891882211819656) (lf 9150296715071022415900) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7047274535) (lf 1135043453861691446) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3178833) (lf 6789194529629104635916) (lf 12013707411)) (node (lf 16308920467) (lf 918844288233209928) (lf 1098987168514752580) (lf 16308920467)) (node (lf 123709085556937) (lf 7822230222052832739358) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 698139315229851656) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 33537050976269) (lf 10469531676) (lf 972859992816402452) (lf 33537050976269)) (node (lf 4362543145) (lf 131951865233436) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571222) (lf 1008916274136809512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320661) (lf 828747553654112278) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88859811120682653817520134) (lf 864776894858919964) (lf 8707691947592964833302) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 123157382692916) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 7527136368864564609070) (lf 6376054863) (lf 6376054863)) (node (lf 8389566573) (lf 135250333057092) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1204363) (lf 8120967233) (lf 1108015258624950299) (lf 1204363)) (node (lf 31338833158153) (lf 864780749256523806) (lf 972868789983297572) (lf 31338833158153)) (node (lf 46734412161093) (lf 131954281152576) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 7379562419573154644020) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3375413) (lf 1044909887320522760) (lf 1155085)) (node (lf 97318524510375) (lf 864790095440904244) (lf 9003056034351061729318) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 810733700068573212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807456308923179341512744) (lf 9298276011418640646208) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136348821) (lf 3539291) (lf 1044953870201847820) (lf 117110136348821)) (node (lf 103916265447573) (lf 131948912164931) (lf 1044953874765250640) (lf 103916265447573)) (node (lf 46734814781461) (lf 7896107270340352737310) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695761) (lf 828747552983023628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546511) (lf 12886237248) (lf 7674674278363839266836) (lf 10671546511)) (node (lf 94905178124558540946620442) (lf 12080021544) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 783720896786710572) (lf 761939) (lf 761939)) (node (lf 9298276040562678857908) (lf 936838890701586468) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 9002650693891923230728) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 3624206371) (lf 8560118002699601379364) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 136353133035596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 1080962874132250676) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3522875) (lf 8707908112678497615880) (lf 774704907278172292)) (node (lf 62125695688749) (lf 117653516083254) (lf 8560226095687728234544) (lf 62125695688749)) (node (lf 44535523139655) (lf 954848888547295260) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 1080976068271784012) (lf 1925227) (lf 1925227))) (node (node (lf 47830836371475) (lf 3342697) (lf 6789140487533087719438) (lf 47830836371475)) (node (lf 65424767508519) (lf 1135024762163740739) (lf 65424767508519) (lf 65424767508519)) (node (lf 990910679573217428) (lf 9298239963929923944478) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507057856689) (lf 828747553117241358) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 319523) (lf 14362632278) (lf 1062968269248233492) (lf 319523)) (node (lf 8389140541) (lf 109962706092076) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 7527172396562072010796) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 1107976778201088038) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 738665110243147784) (lf 4764917767)) (node (lf 97318390292645) (lf 918828892922937388) (lf 8707800041680603316260) (lf 97318390292645)) (node (lf 12101532530700077006856) (lf 138552827412566) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7852564517) (lf 1135017065582231606) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3342663) (lf 7305649320498383061004) (lf 783713206178758790)) (node (lf 105564995961004) (lf 963875879145463872) (lf 8560226100085774745656) (lf 105564995961004)) (node (lf 53331750412361) (lf 774706002561171486) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623227781164) (lf 1135043453861691470) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 153933104447496) (lf 3539321) (lf 936826793187901454) (lf 153933104447496)) (node (lf 35737953558569) (lf 10469310492) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415315) (lf 1116991671687872552) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415221) (lf 936833944576983060) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 810742502000967812) (lf 734173611149213724) (lf 9002758787979561713686) (lf 810742502000967812)) (node (lf 16980091037) (lf 117659421818926) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 9298239971626505338924) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 118759605100600) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9740205152082650513412) (lf 3211559) (lf 7305703361494888349704) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 95662008352814) (lf 9076590809066900946982) (lf 8707655931444491223180)) (node (lf 1044953874766045320) (lf 918820090991149084) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1908967) (lf 8855337980866691924032) (lf 1908967) (lf 1908967))) (node (node (lf 14161436819) (lf 3391829) (lf 8707655913298387664908) (lf 14161436819)) (node (lf 64324987412517) (lf 112155421147203) (lf 1062963868517138500) (lf 64324987412517)) (node (lf 1080987069898653896) (lf 864777994169139230) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 792718755695558664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478164998020038606868) (lf 13087522846) (lf 6789140490831622602772) (lf 10478164998020038606868)) (node (lf 12886417588) (lf 94568603549726) (lf 12886417588) (lf 12886417588)) (node (lf 123709622509781) (lf 1008918473160097832) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 118757322350614) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1035923583015338118) (lf 954848888547205148) (lf 1044917583901917206) (lf 1035923583015338118)) (node (lf 4362543153) (lf 12885426230) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 8855337970971087274030) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 1044943975603830854) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p39266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c21c8549029a0d161fd860710190d0e02b87d529524744a3886810cfa06fc2098f9f1f3620fc42288432936528c4b188c112421c6c9168933129a237c4b98883282e10e4a4f81f703ea15343a3874d06860d1414682890c5a498436084d111e61fdc4a4876d104622ec1dc839ea95319f40df80570826159c0a6814f01d603d48c1802f00fe501441f884312c624844148883001607d406794a7833e4512a52c1f72933526443e54a38d021ce4a4d54a1851a07d2a4fc4130cfa10e42a487b8a93b0a1c074549b8cfa06fc20988451086230449088df110610e40fa8549050e525c3dc549992c220f4a3854978c821c62a4ac185008e0322a49c2a727955246a3f948f8f8a4982a46c26f04c20ed2a45d4750ace522634394878f8a51049305485827610e2a41d38511b152060ac91d0a8ff003400c853b064a04a2a3ec40d070951ee34387b8a8f3248444154778b7212caa3ac7c124c551ce0279471a8d601faa37c6510d4151b6350941527f224daa35c033248d15ee32087948af315e42db857aa8d301d49d254678a2215daa32c047030a508aa31c34728855186224945f8d42517632a9246a8b710340d85459806200b487054578cf2153c21c54559242210aa29c68d00d21112a28c6650fb61ae2a21c1bf2885513e0df828d03ea5136069944b9102213e4aa884ea89315942225447802200340a45445801a052aa21c67700ba07daa20c74d0fa61ee2a1fc419087d50f62398088a87701bc22143358f620532198c33507460cc29c1c075270550e62b1843e82a301040408017018505360a8801902991e7e1b5879ea86f071402481de8f3f0dec1bb8e268f3303d4091470b8f3e18cc3cc47078e1618c4383543589ee177425e488b9292222aa19c6750d4150c607a814aa85f230449f41d3837a00dc12881d2a85b047c197542b8d8a1c22a14d36b076a1d5417c54278e9a1e6a101c68f040522fe1cf88cb117d22b64ae88aca84b09f414282370181508e04880c0a84305cc0b680c0a83f0244070541d839208dc014540580ae5012a0dc33f03ed50661438718a82f19f4a0ac413086d253e04680e2928f251c4a75413874e0ecc13d5411838e1a2c326528f80aa015c947540f81ce20f29fec45327f95036345806703fd502e1468bdaa81350245fe876317e550263b2876718ad21ce03f887312c620fa44dc9551135500e07389369133258444c53fda7fa500c03f5407a7f223daa02c413086e01fc46b940392c220f2a00c235056d4ffe2618c269203257448053fd882606fc43e88d703ee1e8c21c495b8cfe1ad2419c83312b54fee2088426a7f3258446b53f7837a074a9fac06501054fce15b8718a7e3104432a8457084d1d3e3a785c2a7df1e4440240c981ea0492062c0c5001e03229f6c5e309694fae0b583ed026e06629f4c16b07de03440cd53e78d6213e43a253e587ea4f8e3d5880c8ef71e343bd864c894f0fd42ff880d0d0e0f4c2ef88070d8a049a251c4a30b42129a9f0c55527bf4df443453dd8bd2201a093c805100e1d34334864c8013049c008812c8007002400184990155022e0e280450cda0c8c0f2408981160034044482b801620ac41453db8d9612329ebc07327ad4f663d5880d0b6e1d6242ac95d10a94f5e20c85710d1a111a9eac6670d6d4f4e32b81d2a7a3071c100487b883221ea9e7c18702454f3630481b6a797071c34281fea7931ea431186a0a78f067c0a5801f01c14f160dc85e103614f0e0cf80df003e052a9e0c961126d4efe07a814ea77b102c1da53bb8a22170a469c92111a54ee60a4801f01bd4ede4b18872a76b0bec1c053b388c64ec634193ac90f715942308444906303dc1da42a3906221ea04ec17301390a7e151829f07694ebe24685c28883106422053ad8832110a9d2c41927494eae18c866d0ea21e729cdc3f1081d21969cd8864a75313349d3c83510d54e963488442a7471a3c10053a1838e080a9cfc0fb02914e7607a8148a73725bc4915399823a045c01453978bc614fa9cac419088d4e4e20c8691088d4e460e3869104054e3e2ee84f709694e36468884992aa2122477c96f11dd25164aa8944a7171d343ca48a78bba12d241cc839114d4e264aa8970a70f177c1ec8806a70b258c46753838d2208029c0c923121325bc484537f90b6249241ac83511e522264b48888922324b4488537d906624329bdc911125a22c29bcc8d3124221e29bbc3cf26d14dd6451895d10b94dce467896312714dc60b7817301c14dbe1628bd6a6db1b1438146bd906622b41a646bb8d7618bc35e496b906e25aa9b5c1c903960ed29b4c23505014d3e9a78c2ea6cf122c2e15365801e03829b1c3e526954d86462885b92d2216a450c96911414d7e20d841d0b854d762868554a6b702ec0ec8282a6b30c4c9a9535788321a249aac07308854d4e11a83d507694d460b485d902fd4d3e1658bbea69b309c0688b88907720ec48485549bd30f9c1f28de8a6970bb41a6493190e2039e4b0887c81cb039400b80e6919320e446448979072225a413c827126218b2449c9491125223e4b7888ea69314442a0496792d2259a9a3c8c3268b25bc432486d925a21b29a1c3d504f94d062f985f51a6920de41b8860a67f2f340538c3ea67b05ac2fa83e903314cee24484b2a6734ce476684db1db54ce627184e91d81) (ReplayFast.packedGroup 6 0x152421c88dd11ae24844b0893d107a0e0ca1791d10ace498ca969261064a53cea8a9182a85f0d0c22a815523060c9493086530f8a50ca9aad527247650bc90e924f0686418c22a86750452548c8e89355230600bca95926329e61cac3e086a2aa5b194c3df9432a9e7015c1a1845529e554ae02b83430cea08a4a6f8385033e0ff48a2828d0e562262a94c343291635ea9aad24f20c60d0c3498479068608a49aa5527a0c60d0c11495258f962ecaa17c1c7285e4744100c0710d160802a17c343249e418c02b869302aa460c23c942eaa47493c8318343045254863498155230611e49aa551fa8b201faa8dc72b0685546613383b4aa2b00bc03f550980660d0ca79c229299324f4a57c921108601faa40c075272550be1a1924f04524d54a358343249e19d420984550a9210e446b8961107a08a403f53558686115420985970a3a532c29d924724c21f14019842926e650ca92ec3430ce61f04a304443908a50bc34f443fa85e21121a1d48124ba52bc92e94f30d0610641a18449087e110c831443faa2a49741a18449087e083ca84443fa4ba53cc3418419068611249aa843f2a2a0d1ca8c92628adf15bca64544980e65122299c5330b85545e34184192a3510fe21f925aa6ab4d548e8443faa2a06fc02a951924c619ec0fb8885118225641a1844924ba53cc34194810832545c03991d102aa460ca3f92610e921ef421f87a8aa33546492d551d883201cc2b88444887f152421f5519a4ba53cc34184192a320d0aa8ad25d29e61a0c20c83430892545490e5481a9e64974341834308921064a40844380d2110aa8dc4490885520691d906329e6545c0399480aa331124a1c5517a9e60d0c22493b124b9545603a8442aa2753b435b54f587fa06c2a79d4f329e9544622480889287258c4a1550f8cba148c3b8550d8322052a425c96110954ee60df81f5050e4ee244cc1bf1131542e30483fd037153ce9278343089e491aa78c06129e1535600794d4916b25bc45a839e929f48ec3d2c15920c50d0e92e83430f4a253ca57806f228a01a48318075243a013c00e925b08ce53cca84d22d2a0f1ce435d54f388ce1a0c10794711086248444194a10cf650e4931494f80d2418c039894e8f4b4974a7987a4a9870d1ca6154998fee37523d2d25d06861e94a579498a97b0a841da54a58c721ad2a4cd25d20c60d0c3d294a5243a493c33e94bd293252eaa82c3d5066552660359145009e083ca4c94a1837e083ca5054bda0c647443d2946b294a493c90e804f297a540e03f867d0826211442188c11242237c441843902761532a52d06324b601c48e887a50d0a006c3f0815523063e741c1838503fa0c5418f83f1055a0ed23d2d4f3249e418c92d923b009e00344a78071243a084c3d2815b230619f410981bf28d6104c03f94a5107e498c4b18567119e53f4064859503560532a80c6630d8a53fe3988704a9fb532ca5454fb88321a0c2358442a9f3071c9c145478a76166a2a1c5430b62151aa7bc04301050d0e1a194f5a0c64974a79c08908e6496aa78d41b297e498aa77d41501ae213c46d54ed8c621c62a75c6810d6953a60218080a9cf0104040489983ea0b5444c887ca9cb199435c54e38082020aa70c33d03ed530e46e94c30f51532e29d94caa9bf159c0a654dd864a14ec3cd54db863e0c541da541b837e506aa6cc1850181535e0c281b0a8931a0c20c8467289153560cf80e0a7970a949e554d38c7a18fc014547988260d1ca2b854d28f22372a64c5690b8552fe2b3814ea9630a1c071494fa90248ea312c185008e03021a1d25d06861894a58894f29a552c6a5694be8c4b189431094b12992498c479921d294a534e91d87dd2995529602a833f29495326a6494b0a9a31eac32654cf8ea20ed2a58d4bf296219fc9278057297e51ac03f93d1243a189431088431242220c0fa8287299b1cc449954cba4c2197492354bfa4be19649234343a4ba52fc1a154c98faa496aa56c67f2959531e20682e6a98b05548e854c39242255aa60c565290152fea5f925b0fc2253c91d54bf929e48ec479921d297b083ca5dd47d245952e604880e2a96f06140925493803e031a4a7c213044a4874a49922c868749744a78342a9631cc4341949f8cc61ad2a0dc67b28351afe362870486870d0c92e924f2962487435f87a524b524ce36287188f4b015ca3587d50fc201fc931923b10860cfc49088830a991afe927946b0cfa06fc02b841300fe20fc422884312c62304490893311be220c21c854d03ea0a1ca4f92630f4a18b435f94b58e6219fc38c549f8cfa06fc0fa8287293d52ce2a4814ea96323cc92e54af8fc2496aa56c6630e621ad2a4fc681293e1904a55c7310e310d0e92e8343129f253c92d54a790b6219aa51c18b0255526e0df867b068e07da4a7c6830832119c2214343a4be4974927834324b515360df867d03ed0d0e1a187bb00ae51ac03f88431242220c42288c111be20fc4b18829082615348e8945724c623cc90e81bf0cfa528c0fb843903ea48b40a08287051a002c4a791448a9b1eeca53854d2935529e4218921110623cc2b3921d029a06fc33e94a303ea48b414694a6a9531474214924686870d0ca4dc8f3243925ce4b489250c1d23ce34293d08687015ca35807f108a230446f84130686498ca2b91d10a9b19f420988451182)) (q (ReplayFast.packedGroup 6 0x237603380808a4348741a1924f0cea148446e8921127a48741a189710d36071c03d83430e5648b4153940c8a4301ec870926300ce0d0c9278675082610e4a2b85490a42474292fc44d248d43860338d94a0c723044424747842a1d1a7cec41311ae52cc21c4d7b92e201ec1a18675042a1a8449b896110fa1d1c8e8806501ea53c24b8d45d0685255e0318081127f003c071412d868619d449f812c921b500c34f48cf88722374490893d10ff1cac34f47c3868619d420987d90fbe498c93087490a9e530ca2b451f80ca147a290c07b0a3f053c0088080886f1a1c362864c884f00f4209887f110a258c46088cf11be109a214c03d082624e449b896312c2233c46b8427884e10a421c84370a42147c2fb84830b5a24342aa47a9842a1f0ca0d94030d410a7e03293c684034d9404041fb8f9650ca096d51b0d3d01ee831807b00ae4e0c927407ba0c60d0c6bd8217243a53e492d9063068635ec115923b025a460c92786750826115403d85490872237449089570f5248b4206935524c6549c0fd947f24c21d243d341fba0c60d0c6bd8217243a1ea491682a720c60d0c6bd8217243a061e0e381fa825b418c1a18d7b042e487492f897080f70d0c8318d7b042e48740e3820100f502a60a6819101b101ee92d834320c635ec10b921d030e01b48a2800d0032474492f9183249e115433a8413045648ec3d4922d1f3a51fc930865300f610349aa926328ae1efc46c88dd12c624844678847127a53f434d8129024a04b438d831502ea061414f82e121c2090404780a8a6ab1f641c24c2b838e1a3c0fe4187a3a2493c1a1906308aa35ec10b921d1b2a498c2a7869308f230aa096c31f030e04b292fc15520c536560e393a29af7418c1a19461011923fe346943890872494414c96911fd111e9b08400811b023492d420380e64e4a0ffc27305d102368318343040602342a485630aca498c8e8805303fe54a46bd950883ff0d0c04682030ac651d2046c20320c64e0c1019063011a47440ff946b29e507fe101808d23a201cc2239063068620fc42281ff12c6230490e88cf127e19dc9df9183005e20a4931952728bd20a603993bf23060d0c346944124c2491c32985230f931044214408d868607fc90e8677011a498ca318885118224fca2f8843011b07fc90e9063088e080c3ec87c9248e1a341a18677037e10647ce84110caa00cc3508939126e258c4b088cf105221f421394a92886123c2ca81330c32184c3dc800b0c821d4c04693ae8f931a34a43834283ff080c3d4922d038e01d434882a703fd111e91d844704051e960df81f68e8f06fc33b94e08407418c1a1924f082619d402b82030a9210e446e8921127a4d541a182030e8e159ca3a4747a3a21eec831924f0f4a0d0c3d4922d02aa460c2068381064a523a101d24f0406418c02b94708407493c3d2874723a2080c93183430d262114460893f2a5a49843ef87c9029a18041fd880c92e34744038894d8d164f42421d52724c51f2623c85988e8f080c931924f0f4a418c02b84130686515c2a788dd124224f4a9692610fbe1f046ca4203a49e1e948318057068619d43d4922d0fb2210c34387c90f725104320874724c2194ca198939126e24ec4b1896112aa253443e8971040648740df81f5050e1c6438d873524be1fdc411876d07fa4ed24a7c2872971210e92787a523a21f64831952106851f26a4483428f4b418c02b83432476253c90e87a523a21f242b3854924c61f0c19f8d7a8f93253c90e923b20c6015c9e488430f922484931888328354f2691d894f243a1e948e8906302b654548c1947301ea015c1a194f1110a230449f951f2866532ca4a47c9837e0d0c33a884510862304490893f110607d414387c928de1a8c92f871b0d0e24ca3e4c6870f914d56a2e9432929f1ea4916894f23a201c492ec1c7054e07ea101c2a700e2071c10147c986861eec3e487b90e9a49826bdc677037e07dc44288c1127e25649e449538bb6187a3d4d063068608a492d9355083235ec3dd94c10fb21f7c9c1926324c21cac33986530e921a7449b896110fa254c92e8689298a11142a485650f524744a94c3472a1353e490e54c588925422a60d35524b6418c91d94c124764d54223c41920c605648e880730d12111a6bdd063068635eca30c45b248d49761a1807500de4874a9191449af74d5492d90631af6460c92e856529894976831925b26aa35ec8c1815b24764e0c0178343045205548e8952928c2498c92e807ea70701549c181c72439497692e8844a8c301cc346838508120e0c0a7944101f60cca92ec8c1127e4972a2cc5ad121b24344ae89189af74d5492d9063068608a4a2c85630aca498c8e8867300a6549c6bd950928c1549e3e08342a8b34d54831945923a251ae03993bea4bb0d0c114925ca8b3014ca40921d0d120d0c114946b00fe0d0c33b88431242220ca179458a70701549c1921caa4719dca5055158f960d0aa17c06f27294d5692d9063249e4d54a1780570fb2498c1a1845504521f7c930952d2a1354249235459a9424512a17d0632476056c92d9063249e4d5491d815923a21eec02b834308aa19d41149183285e5254a2c807f108a230449f872b0d4550be02b834308aa08a4a6592472a1250ca4b9c97311fd4d56831924f00ae0d0c22a8675082608a4a93923b26aa) (q (ReplayFast.packedGroup 6 0x49661a383850fb24962a45c08f1cba00e424c88cd11a2212c42480d3015a0a1c12082de83f706440dc8609027207ea001d245243601640df925300ca4e446bd90df0056010ca4594b30005493692694a184e61cd417151d7a39a475c9f88273091e0542a18c05901d61d1c8e641fb98ba164462c40eb8caa08543508939126e4e14a508e5d00ca539c0fd403580ca539c872808f01aa06440a5943101d6461c01a882ea977177c40054b383220532a54c6510e3e1a6aa50c05901ce4fe43a393a3239d525649c93851cba539c861548b8822023c72e803929162332a48d3851272517aa47c2732481522e425800b01aa03aca86548980d251aaa43c5db0a7d4ebe02c93aea8f319dc224922b27464fe4a3c9228a7d34f2c39693e8a90b06140045479926e51d639493c8a8e717742595471891e125c061946f84e6499a0fdd0df21ae43749d1865527f224dc0fd546b8d124e52a2bd4572479233e91f90db119e48daa30d2312452233c86c53c18232040272ec0392781347e32e87c89a03340468f81371cb9340609d81391a01517e394869a92e3473c2618970a8bb0a340fa545782ae46128e3c6770cfa494a4b8d1c700b2473c8ea91c9042225c2a29c2f30201513e0338084a89716dc30f496f92de48fc90b8211244d50ee31093fa919f00e49e08675119d50e6033925ca1a343448ea91cf239a19d4261805b0072233c9e046a591f62342351c6a50c421a8aa0dc06908813e7e30381a69f3317fc30f409d891602727cacf970b8513164168882898312649fd4179a7f61884a0a41778e621ada001c4c3098213149298f951f32437c92291812436023c20893c1037e016446688d10016212c42480f101de000c069817902ee0a3c1488f9ea82f494c90d82112455503686b849924314ff69b993c8a7d3500c9e453dba792195401e8939270a1f229e9c67528294f2e02c828d0cee07d29e4c6550d3d4f1e33a872d282a4f0ea0384f2a6c7130c146808f0cfa4d8a9e0c49927e14efe3f6874d0fd525c633e828d12e2498a9dac7d50fb61d6432653afa74619f41468970a6c7035ca2581f492e3237c83181f492df25bc918820d244125be10a8227242925a6915872d24a5258e348844492c31a0c222495d8cf64ff24aac059289d25260238970928301ac9e1493580c60202496c0512a4524ae02a94a092431f7ca6e491f80c251e248ec41328ad1e7e1fe879e923706f49e9417f82d205fa0cac16b0329066e0b5819a8ffb1fbc3fe41d1837a07420ebc1bd03ad07560de81d4830305a40c0418382d2060a0bdc16902f505f60b4817c88471044211442588221092215c4110855232e1ab9362833b05ac0ce419982d606620cbc16b032d07e60df81f883e706fc0f94439882610e20fac1bf03e910d620984349167232c459486f919621ba431c8cb10c522f649688bc920b24b449548eb925a2412460c92d11d5215e4968856905f2304417484591822112416c92110591b0e4a486c291d3252447448e192922382451c95d114522ee4b488ba904b25a441248e592d2239248ac96f122922a64b788a891f7255447d484792c6211a005c96100151b0e4a086c28c5b24d431645ad923e16b248cc9190b59245e48d85ac922b24542d648bd923a16b245dc9170b590e7e45e839e917322e41cf48b791760e7a412c8b7073d002e412800a905b20b4005482f905e002a9d1c67d00c2130ca0a53938d1250fa9c8c06529cd1536030854ca7071064a1d5365838e50320e9c65b03a5498e0309416a4bf106c9ed525b8bf64fa2927c07127a121ee039887aa48f1a149ea410182e2040211fc1c9047d07f60e381fc891b106c246418f82da063a0f2c1c503c907860e281e083c707140f144458832111217cc1cb05f1146e20e851a83bf07140ef41a782de069a91dc0711b2948b6346951ca43b01c4479514580da4f2a46bc07527211ea602d8061227504b61c183cd070901ee3d4924f025a01ec46b806500b645128e8c5110ae545168a294d501011ea603d87a908d2496a142c31b076909fe13f83a50509235e03d88d700ce496c8e8921d0259474603d925b11ae019c8e8805f249e487634884692759235e8e8921d11ae496a8c1c06901013e7e2d6839f24c624727cec68d2759235e03d805d11ad3e6e03493ac92e30614091801f017d235e096846901111f0e03483438d124eb214fc4690832158ca29412da4b61f0c91d8343053e522c096487d8d8a1c02096c343249e497c14f91d110fa460c0ab923b025a48b43dd947c919f520ca0a4885832206e2096d1d112e20a7c1a1807b025a4874870947490fb496c14f951500f648ec021834329220202096d24f0686084433a8413025a2304442854d0276233a3e1d515053d148633a8f9d278250ca14fc343053e01ec349842988ea022214fc07b2a2201ec3e191d100ca02240408011053e16240a7429f885252ec03d87c323a225c429081bf0686493c33a8413042250cc49b896110fa235c0fa8439051a152414f91448f8710a44b885210686493c3e181f7042252ea0fbc1bf0cea104ca19893712c221f446b948503ed35ee0328080885310a422487a9811201ea214c3430a4248ec10a8971249e19d47cf8f9b1af61ea4a19918302ae10a492345218686493c92f852090c321841cf9263925a22f2930c0671299) (ReplayFast.packedGroup 6 0x4b24224846908e64c7499a805f0e5a084406a9239254113c6893933101524b24032930d01121124234846f08e64c7499393350cea126472e872d11a207ec47d821109e2486c950525989ae126425b8d48a4af12646b95255808a078a929d3fb26e61a7a8a1c45701524b2439681fb2286449a01bc03704924fda926d26f249719849865245807a0c040ea523980ce486e261826722d548664808918a3af19b40f251d58b5e15da8e9c66703c5473e26193c6a39b235415181d4a3971954986489980b20a3433b889884eb09d40ef51c7808224d28c3c045010502a60549439254146062378088a2f74a848a1c06729cd02a6054933092e309ac0f1415180d253ea054d51112e245ac05491c5011211a42378473261a4c749939335007a4e8c46c9385276e4fc472e848f224e450c0a8514783aa49ba8a1c24104d649bc105891aa28301140ef40a981524c74034933108d253da054c04311ba4a840449331261a11cc99a846f264e25c48b5805b0cea1124261941511b24e1472e912711be418c02194e900ca484c3a392ed28fe4cdc054820b24de09ac19081de8153016c3e280a8a2774edc0ea50c383562e424b8c0630102018c00788ce92d3108c46648f78f961a8246dc01f0251233e15580e2909f0aaca5c45b3896e14e624c8ba68a6719dc9f444ef808a020225ec677042e07d217ec83f107a4edc07381d527ee07d43d283c105fa08bc1f5882511560d3225bc4b70b6612f2211c67d00c2039ca5881f484cf0acc0c341fba7fa39720bcc5390a6503ae17d800881b31dd43264003a4c2000a01ac2670d9200d206bc0390932035627888f911ee4e149fc8178815319d432a946c812718e43804035812608fa001c035227601ec04480030152450c33e87a9227a11248a3847322924504108872d279224e449b938501ce4fe472e87a50872430c9c8813b225902a689e844908d601a48a491410cee08443969495279100d60018089089201ec01a84c300b602a490a921f08e6488490c86750e5a1954a0a88d911b64fe49c28847109e23ec49b80d509e613c434d804129ce182424787bb002e1654a6c917a81ab486486b940d011e00e427880ad057e035a054c03500b601ec2618089089219f49d188db11be213c83180d508e603ac14680d903f202a409b91d281d7000c04480d508e648ba06ac089089200d403d93a311be418c46d884f0cfa016c261842d0006035414680d903f202a409b897081ab000c0448449006a01ec9d1923100b610b49fc893711b623ec46c93850cfa130c91794792452518432a804129ce005c07587bb0d2e108c279848f0c1253642ca88cf22f900d601a91cc815719640478039049a02b49c693fa806b01ec0448003291200d4915844924a6505c4b491c72796039c49b93c901a9000e04480030f7602ac8a3847322921f2ca3e913e815702240fd8473243e02240fd846b08e6000c224807b00b2494492484c32746236446d8847109e23ec05590e30082539c00b94712746236c26188fb09de206c27841fb80061eec8c081fb24421f2ca3e9216a2f745ec467c51d007a1f220fdc05b00f6130c3dd808908924e8c46c88db270a211c42788fb119e499492580ab21ca0104a738017003207ec935827302a202fc2478185230e00f4212851d0b2a18240d784ed0e360ba2467c07b0f7651f4467442391b623ec46c9385084613b428e86090b29233e224851f2746237c83188d9270a016c26191cb0e8e233c91b804129ce195400c91cf27e2108c01e851d296e45fa8e7c48f092e523c0a851cb8f96472a8e6d4892435460604480032302494c2349264a3031eec8c0948924a1460623487cb28fa48e28a5c49727e1035692484692489000e044800308e603548a344efa4c6501c27740d58112000c239921f0112000c239844900f6016406a84c32746236446d9385108e213c47d914b0156438c02094e72722005c00c91d328e246040c28125017e147413991cd084546068c29181007a1cfc9fd91cd8cb2499a8c0d18528ae00f420693fb05d21964a37516d8e72256a8a5c08908e6492286ec6650d0243463e786b481ab0224001846b006b11cc92840038112112403d9489000644ec8a491472286471c3d491410caa524472e90c32722517c896893701ce4fe43a3891d227e452c206935480075224044844900f611d400184c300b600d406a41fb892e196421193fb0a3a00f4a5b918681ab488490c86750caa50549fc893728bd00d6001805b098611248e393a311b2236c46f8847109e23ec831803503f6492c8ea80ab21ca035406c813703f1035614394a124d6125c39184f08157023c01c849901aa02ac2778191128705d436fc609036507ee2248003006a4e8c9fc893711be418c46d884f11b24e148e3805b098652a4a1886df081a250c0fd80d9050e0b9c926871b0caa1a6a0fdc19103f606c48e691d7030a00f48b64943889243440fd80d501b2023c14390e70e6a0b9a36fd23701d71954a2f4035a7464fe449b88df11b6213c8e381bf00b6130c2099391006a52cca5480d501b2023c14390dd21ce03ac39a94c7119d000e224921b24a619dc92280eb2472103432a80590006473c0fd948b21be539ca2f8939126e250c9c280e724b207e414382df05ce0904139871b24aa125c36f93f10fee00f492b947f2301)))) (q (q (ReplayFast.packedGroup 6 0x471402581f6929302a486080ef04ce4a8402a81a1001a01bc035931d2426252499a845502aa486c8e281f783ca52c432793370f8a07da243d38500aa06fc019865510561f249fd84870b9e45ae2689147906a245a4a4c0ef00d6484c0068667243607920d0c0ef0152430413392a104120684937426780da099a0d0c0ef015243041098217041e4bb499a92c90cce0aac39c895b034207941be82e6834303bc007800d119d03be05490c101aa4a8407781a104122524025926e834306848bd80a9218245ac028930d006601fca2a893d107a039c06a92a1239651749649355266a195435087bb228e10341c05147834245ec05490c122d60144986803300fe20fc9db80ef05f60c848a35355815243048b5805122f64c34019807f034220fc9db80ef0cbe531493783830cc20bec0ea51cb834245ec05490c122d60144986803300fe20fc9db80ef01aa4a843108677266a197c93781d505f653141c141a18342498c40686072395498ea6192ec83434bb405490c102b2484c0d091cb81de03d48bd80a9218245ac028930d006601fc41e93f901aa4a840a4814d00e6152498e867d087145ee05490c1261a116c99a933108b24c9c39b844927d10a4632b80310cee014441f883d276e039c48d81d5125a12f43d282ed07820a3c14888b5110e09624a4c0ef01aa4a8405490c10412084c10b926f25da51c499a42fd8c76525a156c7370d6d03c602481e281df471405490c128ae471499882ad266a035495086770152430410b8355005e06fc8b58051129201fc41e945501ce24f425e87a5052203bc98e82fd264e51d498640ef805e014403f883d27f220fc209940508721324067882b01da03c4077834d26f6155217ec0a905fa43024a4c0a92182117422a9327263a0bf6344887b24b10ab605490c1005e0354950916b00a20ab4937820926aa4c7433e82fd25925174441945522f601fa17ec0a921824d5498e80d525420ab49378209005e45ac02891cb00fe1ce44a48739107a4fe4073883f01aa4a8405490c1055a49bc1048355005e06fc8b58051203e408ca3c931d082619f493181f5019e20ac076924b05f951e699887e108ce1aea156c667055a4b2439c94c512b50ab6333867f0152430401780d5254245ac028820f26aa4c74998867d0fc224ac35c8883089252ba06ac0a92182525499a921d242609d4a4a9335055a4bb4a6092c90152430432f926f04360354986465f809651c206ad495266a0ab4976947901aa02a4860916b00a2197c43c945500fe252622494c50d75197e06a9495266a0ab497694d9266e197ca3c80a9218245aca6092c900a200dc0ea912705f6252403f8185107e00249c2851d0f910ab6a4a82ad2669536633287dd12b553563a882f8a92b0354a609494a947011ca51549581524304964946d84521cac5d848fb92161542279c72b279110d632b80368563025492f40d58e3645aca6092c90d16035499a8737264e0ac438993a0880709245cd42b1855a4bb405490c100a2003403a931d09860ac410d840324dd0ac605490c108a651e403f9405107e20f44208621270a4fe447d843509e6152430493310fc2165428e87c926190ab605490c1055a23ca06ac0d5129a02a486082ad80e251b206ac0a9218208a438d868b00a2408497681fd29f24f4415882ad263a006400694cb24de03541da831305f218cc0f240d58152430402894cb24de0354a4a9126a99719d422a80310cae1582a4ac6750152430422a94952965531e366823ea98b1f8499854c3a42602a40ac90c0a9830a9ca5bc68b03f952ce016805100fd52c6025832923ad52a619181e48ac3110c03f455d8ac215742e154a1891e4fea9e3c0a9218205549e35495a8aa24f49e4930ca9230c84091548f8caa522e3e493fb2913173c286947f894a23a448b4949a8f2472c98e9355238a011ca38926f261a472c98e9355238a19840ea93f705f609044a45479815243040158031005e49bc8e294718cce51be19081e4a89f0c0ca27546d82b2484aa30c0732761517e33093faa6e71a0c9b9545782b64bb2a27c65f03a950c698694178cc21302a06c8151af94ff634186b68b6716cc99353e98c3a141a9e3c19f24254e3603f940f03e91d0e3a182e8a6e7118c9c153638d061f8423386b8a6ab02a486081552426512499852618fc21ad292cc1552425100e05490c10cce07940f183d52436484c90e92a10426083c97692c904be408418983b508064cc43f08384a43702a4860815902aa4bb419091c4a39702a4860917b889e4c328a1c6090375253e09b8c0484eb05548e240d5863a09d2054d331011203544a780a9259211cc99a821122f5253e99880d5129e4c74034846929c5253e06a80412662253c33a867d266a4a84239944e929f4cc44a7943d2669253e99880a92592472c4a7806700c64a848b593cb01ce24dc91c921a929f035402080832396035499880a9259211242379327261a48e48a189372542039c03093af03ea253c8b5493f927e020a91cc72d08a21a7a06ad33101aa486e8c0932681ab449c99880a92592035490d9239010e11242348473263a4c3499a872d0cea07ea91cc0d5224e02a49648045261a49bc13f824924b1486e05492c9009e01a40338063263a4a849b1916a89e319fc35c40d5a24e13c4909930d0072126404493310152) (q (ReplayFast.packedGroup 6 0x8147dc55638e3255869b882b6a93b0e9c1d9828114ae05c40b98f2d1f76527401481c51f4a09241028a38a93b0e9c1d9828114ae3eec796817302de10647f99001007219f403095611f4a0924330820527ee527443855618c6a078aa4ec0e728ba07d4a4e8f4a94af05c40b981c7005218d452b8f2d2ac2078c7d255618492262252bca570496262252bc63514ae09344c44a5783c63c6252ac17102e6295c52a8028aabf092c78c555da6e23c4a0cbc139032d4fbe2f283d927dd556e19181e0aab3029c0c055578dc61bbc326554789b61724053818112d2551aaaac6690a79554e1ef85ed2a6e201c3ba9544aaa322b4463554f8d96170aaa6c5cd2499552e0a281470051552620d84b2aa8f1724a6055458dda1b8432655438efa1e3c32655418c7618bc3cd553f88fe11dc3419394921f20d4487425d8172063a12bc25d071a095a988c507096d4bf697e90b1089e4c42a9ec7330d7d54ee2258459211954e62f387832a6f0f7c40255358a1a14a2a99c2b10b85530e2f694c2aa570eec15e952a861f0e6418744918b561244293553187f254be3d8952d8c062032a95c22f04b154a62868914aa4f177c4035523985e0b6c5eb55218ed60c32a8fc3d3100d54762d88576aa3701b40c35515814e0962a88c8a306150dce1e081cf06e60c42a86c66b03c5362614c8d8909a154263a9851aa9fb01c49ce40f78eaa03da443c8b5110e0952a78d4f1053153ee33581e0a9e720944558348a9e321b444a54e183d20a4aa62d4c512d6060aa6ec3990615536611782bf04b1531636c85d50ff9530e1ef880684870e64121830aa983120c25254b98f0a2012a58c6690d7d52be416862ca92f1bc4372864ca92b1b143348700a8f307a41b394b725094d561ee9354a8eb16e425c54719072241aa2bd37b069950c61ee85df10095066241849ea7d3142c29e53c7915a21a29dcd079045249f29aac5df24dd4cde1049278a66b218c48353318bf603440ce532784f619ac0f2531d8a2215d2986c1e906954bb61d4832ea593120c26852a1912622ba937c6f5100d498e9d384d0a4b31a34a1f524d821605fa925c333075e09f290dc09f0305484ea3d8687292d472e48085248a6314c42e151c582760d3212dc2ff04b545ee451830ca24f0f042e780a72183044c0c1502392d2060a80fc67f0d6d3e6e34281fc9b13225c47a4d538e8e057268fc4a512d323a442f49498d1a3e6a45ec66d03c122de24685c28e8f216c42941df8096077a24ac66703c1109e6c480d11aa50ab60398440831b198401b412b808e04ac0b6818d0b8509d633e81f4849f21cc01b40f781ee0be20d2c657006220fc41e93b701ce246c0ea84bd078208bc07741a1806221cc21a40ef8cee015425e87470f4902a60d080ef019602a4860901f2046099c9508055034a49bc018917b055a01bc03f883f107a4edc0738275084e52e48938495266a19dc32b891b097a1e940ea824f048a1d1e17683eb053216ce44988b6892b03bc156827500de52e4893917b0152430413392a100aa06840d2926f006201fc41f938503ee118ca189326884f45ec05490c101de099c950805503420694937803100fe20fc9db8427224e492c01b442784ea03bc156806f29710c7633b86570e5a1a7a13ad17b015243040778267254201540d081a524de00c403f883d01ce0ab40fb8287097a09d499a42ada6624c7418e82ad01de099c950867d22f602a486081a524de00c402a81a10196407c811940500fe20fc41e9385276e039c9fc93f703aa15340fa843907820bb41f5822f0bee0e7c412889105320afca65933508da4c9c98684bf27f61f2424a850d11790c760d2924c856b17fc40642ada2f606845d241f780de0d0a0d2c0a9218225240d2844906864c7422a8453266a4c9c33f8667055906964a480a9218203bc13392a100aa069498e868906864e540fb91c529624cdc13a93350ca64cc423085650b121604986932724260ad446680e70e8e4bb490d8382856b02a486080330aca484c8108e5d27f6449c24782b102b21574976818d0642002213ac467266107de4a481a5263a1a249ca80a921824cc42b29258834b25240778267254202a48608427238a00bc68f81a504ea484c0fb8323266e0ad4290930c856b02a4860867d00aa03bc46693f9087215249e3815283ef347c05490c1084e471401781f7266a199c4a480ef04ce4a840d081e5001e012498682b5266e25a429042b5a24e4c3433f81a10fba1ad439b85b284eb02a4860842704e9069668f80a92182109c8e281f7266a199c33f80ef12920714810801103ca0c4c191831d24b2009c00f80fd0eb2193436683b5056a06940744d1f815243042139457238914862918d1e884f07dc99a8949009651c4931842701dd07de4a480a9218203bc0fb92ed24c6056c8e28427833e4e720fbc0ef04ce4a8433e89490152430402a81a103ee486c19083232426471499b93c70ca64ee405490c101de099c950867d00aa407c8118427261907de07781f7242614848e293c72662472c99b87df0705472e90980ef04ce4a848e5944703c9472e32980a9218219f402a81a1203e408c3178631261a148c21393db03ea1c6ca0c4521929202a486080ef04ce4a8402a81a1009652c407a81e5266e193c3e2852083ef02a486080ef04ce4a8402a81a102aa) (ReplayFast.packedGroup 6 0x5cca694a679f96004c00a80050cfe198c1d885bf0d8a4ed4a564a138c721c224b1cf7529fa3eaa01bc17102de052a002c0051f8a001478e8fcf142600dc1288f8f00963d5c0228eff03af05bc0aa94471ee900de2da85c10976001478e8fcf093a284c1d383b3050200dc022804b1dfe3d5c0eb815b1f81075e0eb8f57064655cc6d441d79eae16d42df8fd10a8a55da01bc5b50b8212ec0028f1d1f9e127432c8a1300560e9c1d982811f1e00dc77f804d12c6075c192880929323f424b1ceff1f1e12747e0821f1a91075e24e816f19ba19640b680090a3a10ac46a82a303a601f41048dbf1f5653f47ba81391b9a16047e540379f1e05b4645802b00863d5c085816d03ae21e4469949d0855001650983a707660a042e085b5000a3cb425d8ff3006e3c340228a6712c6377c810900b08de404a810c4991781377e0558ddf203b22748094ddfa002402c22584c31b81258e00283a707660a045098ff3006e3c340228a670b6a170425d8f2d068611945e08499201502ae9b88f4a806f4dc400283a707660a045098ff300563cb401b8fa5009602ac80b845b045219547a594b3107e20f4a2a9013270a039c49e8e5d2796402c7dd896310fd372e230834292c719cc33a90212002158c230896281573fcc6e580ab0892113c9d890009b97083c4798fba81573fcc01b8fa50cce3da4055883f270a148480e955b02b63f8a055c15500fe404c7c380572892400201bc21b031a21e4a2a80ab202e00dc8008057089e01fa055c21b031a21e4a2a845b296601fc7a5805514aa0acc7dd40378436063443c88d328aa545ca5994171e964dcc805400594260e9c1d98281000a00dc6ef85bf0b6a010c29f85c1097602ac1268fef093a372c7b1816d293b0434645540f8e6e140a8a5c08f0159377e5098005074e0ecc14080ab0b8216d4781849d0976284c00283a707660a04055824d178100de1d383b30502284c00280ab0b8216d425d8037113b05b40b7865a806f093401b465b8c3a06ca055c02b1de601140218f2114ce3c640558f290cfe196c793847328a1196e78a8f191e420e9c2da83b10b7e3cbc19985452ad5110e33287db0d6502ae32c8721043a246c43c93b711a624e48a58f251e4e11bc1a18f23089a19d434f4005942600140558f2308863ca411487210d1200ac32d8689275a1184793465b9e42116c3288f2522964e1449c869f0ce64e5479385631e61110e00280ab1e461a249d684671e4d02ae0028a130056110c794867f113a02ac2278f20815700ac2218f2900ae01fc41f9385276e377c78c865b0155377e015804b1e423c5432c93fb0a422854793955f1e5d227610793d11e3502ae53393f71e310016509802b074e0ecc1408005113a02ac2218561a6e23d22221c0570e42194411484550cea1582055c4431fe2113c05544438e42194411484550cea110ca59489d913a09342e085b5097655a47f4489d8b8216d434493ad089212ec44e9371281d227612680ab1bbe3fc4143872104520b4ca5994551139503e12695691e81377e02880ab1fe2377c114828d097a503ca594ddfa7423ec26eac44908ba07dc7ff4005800a17042da84b9049a0e9c1d98281006f28545e04005a93a086c32d803710f25154509802b02e605bc9d98005049e52cc02b80551ba73d0cab78fb2800b1cdc1d38005049a0ecc1408dd3089e3fd439b85b5074e202439287f71bbd374e2da83a71012086c32d803710f2234c126802b07660a041d690031ff6374c3f0840f2af23f5a6e9c5c10b6a12ec7f4849d0856374c3b18dd4800b086c32d803710ea212433f824d00560e9c1d98281075a1994aba80ad000a093c224957b0e6e1acc3ee87db081e55e47ef557b849a0e9c1d982810b8216d425c8bc0aaeb00ac1d383b305021274332865b0cfe09341d383ad142a1cdcaba86b30fba103c7ea95798e4a0ffc6dd557584361124231824f00ae3fa2ab9c16d0216322aa4ec8f3049a01e41d383b3050217042da949d2ace1c946a68737097201ec24d8d48a93b093450983a707660a042e085b50b7e012c33384bb2ae65274aad88090a8a55d41078fb11eaa3ef424e95778a46372aabacd491a9e285436987371a9952761268fad1faa083ca4e5573849a0e9c1d68355044a103c1ff8d44aae305cc0b7956f856603a2055c49d015555b61d885bf1b2a556c3ac556b8a460c1c6d65569893a2f02aafc46d28a155760b8816f02aa05247b7549d893a3522533ca672abe3cb2533c249049a3e9252ac17302de03a2509c3a707660a042e085b514263f3c78e8a6709763e3c1288a55093a3f12533cf1d1f9e17040b885b502e6071401484bb1f8a12744d84a5f9f620a347a04a5782e205cc52f4a13a93a0e9c1d9828114ae05c40b98a130496093478c81c514ce00a254dc4c32ab9299e12685b50b8212ec78d83b3075a4dc415b8f1314ce0a3436c8a8694cf3c6c1d983a7075a16d415b8f13051a201c54d4a63a81e01fa52fc1e3038a18d40144a13874e0ecc1408a57293a16d42e084bb26e2284a52ac17102e6297c5308028942b285424d84971e412856792849d1fd9284e1d98171075a05cc0b782b714aa28540148a63142655a452f4a1582de299c5308a152ad303447a0849d1e25559eab3820504363bf2ab3cf8d041e3beaab2d565043a08447c655659f46))) (q (ReplayFast.packedGroup 6 0x6dc1678fa3031a198443c94551b96093ca5980551e9255c47dc4dcb8892113c1a18ffe859f3c2c0db87330cd6534c16786710d121a2c9478fb900fe20f49b88a56859f1b14399866b059e1c0a52bc0e712563d22167c1c5074e16d452b81e1002a550c40241b78d8a083c10d82251f723e8c7f081c70d1619ac52b956d002a193201bc0050e6610d402683b3074e090413d866b29a6377c0db8f29202200b46e58fff00ae0b3c3388cdd0d16012c7dc8f67041e055403f8f85107a00dc9fc85490f7d0b3e6e58fff005a0b3c80d8fd1041e4f447dc4fd18cf2015c0b8816f00fe20f49fc891d0f7e3f447c242cf9b963ffca7f955f059d53fe1078d951f710b3e02b802d00fe53fc420828711360b3aaafc16d02de0ff430e81b4a9ff1ccc49941b7a1c219fc0028733074e0ecc13d866b036e1ad2a7ec67f07660eb4ab141b78cfe00143628733074e0ecc13d866b0b8205b41d685b502de1f5c3e7840f100a1c0435b938f036d377e21a8005074e0ecc13d8f0b1e1219fc33587331bbd534e224834329a6407c78554d38892534c227901f1ffd534e224901f1fe110d621a94d308920d0ca36845b08aa33daa69c4352993532478384571e05532622d845d1fd951b6782844d1e05401e0538bb690f701440298f4710f63cd267bcfef1b963fa221accf7009a10d4a364f79850e29524a5cf5b02aa03b47bc4435809a33dc002871b29a6252c21a9006a4af3fa49da8f92a00f00b411486930b8216d425a8479200e3fa47f68675280a403626193711e81401e01692571ff219d402b94c8886b33dc002804d29a6252c34985c102e205b42da85bf02e6106421a9007201a3e840e280291fde12d423f804b093214fc7b18cb5021a3a82806c229034201540288fb72ae23d1a21ac005009a33dca69843512953cbe3208708886b1c6c21a8419005a08a436286891e5e20fca2a9385127a1a8ca7f81c50cd653f432695171cba4f242908673201a1d3480755178f821f147fb874d1fe953fe03d8e5d1f2553f60b88173038a00a40258f5f1cba3d6a797c02d296601fc02a805301da3dccab88f34886b08a41248435034221d4028805311360b4c14380ed14aa3cd24a5c71b04523c9c79294fd0832545c78c8657006253fc41f9455270a4edc49e81d5063a3c6c0e38f210e3608a435187bb05f63c640188657074e16d43e493c90a3a1d9c33886731e5e1b144a581270e1553fe03f805329fd545e11494fd083205c40b981c50052012c78a815529ff03b478b54fd9e4619d402b8f2100665326a6493c8a9a71ccc00254cb9e323c8c9dac05729954e9615e8bbe9fa315240a54cf7800a1b147798f0300721954784804d074e16d43958cf71e0e372c3998f050cea3f449e48939270a4edc9fd8963091e3bec0e2866b0e0243843438a4d024d43862dd83ad10193f462dd83ad04223bf46ca880c99ef1cac32a8e5d270a24e467b93c90d3608443e08efd1b2a3c4267bc6710ce619d47888f050ac64e524b1c21d0869252e1148f311f52068402a80511f7e55c47a748f78d161a1c7df47bf80ae10e23a4c17102da012c09246a18d8a5042221c3a702da0eb40b7840f0361075e1058f8e826b106423d404d88863f3478e816f1f964ed402681351f8e19d40eb8eff008a3f147c7844d041622747d58fc921c23974a238fd3119a3dd49fc805f0a9e10e20ebc2231f1e012c0eb8f56826b01342218fcd0d4204d477f46a1809a4ed47e584431f9a01142348f8f04164e947d54135842e53e47d5404d88863f347e5804d1f8a115c44e8fc881db05c40b78134809b110c7e693b501d600ac7e58f1d0b8205b42da804d008a010c44e8fc51f1e3d5c7e484b51cba126446a82a303aa042c63f404d88863f349da80eb01da00ac7e58f1d1dfe1d2403f87bf009a3f02075c6551f89013641f93b7270a00ac3508fd30fb223dc7e2804d00963d5c2908fd10e9a0c8c3cd404d805605b47c780eb009923de9c2802b0a3a1f247e246a1a8aa24f433987c10d411efea2a893d107e4e147e286551cba3f2447b86751b963f1a3a4c17102de015c0298fc71eea04d62b2815281db4ed40158fcb08863f3478e800507660e9c0b7864f0c5e19ac3348fc504f603b409a8eff009a116c3a4851d0f922354422807f00aa014c4b147499f9a3bfc22d8f8f02da1d2443c80eb81d607523a4d45511a6505c7e4807f00ae014c7e3887b1ee904d67e88f8f1f8a0e9c2da83b10b7e010c7ab85450666148c1838bf281db3e3c0de8fc508223f4401583a702da16d41d885bf02de088c1058eff1f56010c870924f1eae15141998fd31eea148c18387490f7e03b46508dad19ee543c05081350016252aa4ec22b04463f04a378f8ea76b4ed444e8fcaa76b110c7e68005076605c41d38173276a00a40e281c70c6e191413d8f8f1f5619dc1058fc91e3a17042da8fc5096a115c0fd871b0e094ed67e484431f9a3c742e085b508323f1425a845709322bdc533c08108f1110e00285c102e216d40b98a6719ba110c01493b5096a1cc47e586430cc60e9c2da8701100a52663ed86b4a76b299c66e80051f961cf43318ddf88da1ada221ca6719ba001433183b3074e16d40e2864504f63f2c6ef873d08da1c0c22188049bbf0e9c1d981c504f6191400286630b8216d425a94fe9b9b1e0c4024cdd82e2) (q (ReplayFast.packedGroup 6 0x3924a7cef31dfe00dc00683b3075a032c4a78f0500ea3bf415b828d1a863c2c10893cb1102226c6a58f0d150e3afc1694d439dfe00dc4a78f0500ea01cc1d680cb07660adc77e828d1aa2350c3318f149aa33be477e8f01041a0cf46a84f15a6c63c226a1ceff006e253c78280751dfa0a341d680cb07660adc779800d074e0a0478691d3049a559c6a14ebf8e36356634489329a97093439082d28927124c48a494f9e1222744a74a8784822a1a4a7c0371a9601c477c816f1e0e130c4a78b8c9a973c240658eff07660eb477e82b7051a05b40b781b30c3a3c1c65ac4c317b531e633186b6950f0924a868efa8cb705b40b7865b1e4d00be0b8816d005e06dca488f1494bf1cdc80f4403850e0392057d34d17ad01367f79011089a3fea01bca5f074e0ecc01b8a87008a09ec057804d196a010c44e8c7908063c5263cc5bf0b6a010c29f8c7904923c9a63cc16d1a96043463c4cb5808a32d252fc037150e011452f80af009a087465ac89d1f412a1e040803694bf297c057889d2021297e0578037000a198c39e8471203d258e22884571fd102be4a680ae8f53130c4db40afa6e202ba212c5c10b7616d42df8f2304923e52057c3b3084a02bc0268005075a0adc54387a915122a6c63f896310f2234c72e8a5e98ff3d241468fb895373e341468f3895131b14a5a47a9815e013454383ad07660adc3d483a7084a09ec54d844915122edc1248f9308ae3e8a544c5c10b7616d42df8b9d27622a2254dc04d150e0ecc3d483a7084a09ec01b85c102da16ec2da85bf096a10d4ab28a9b08d62a265448fb2953755942e085bb0b6a16fc9d894ff151308147ca4a87875a0ecc15b8425009a3c6c7898f19040a0a345ce47a9815e01341d983ad26e20adc3d48f1b1e26130ca0547a9875a0ecc9b882b70b820e9c212827b015e01342da8a89096a2a1c3d4824920411ea67c687a91e7219f4261808f051a53ba544c44b150f3e4c7a08fb10492130c1468da091b3112c7f84749984a2dac0538bbe886b2d7c5d380a7173510960578037009a00142e083b302e20eb42da8173038a011425a8cdd005210949b882b7086a1d24499871b0e6223647dc8f3b1f621144261805b01ad236633e828d1e82112c7a4821103f51d265438a890932130c7a044359e363c4c261828d1511109620c8f231fd212644d840afa6e23ed47928037009a0ecc0b883a7075a05cc15b8f45051a263c4c58029008a09ec03d8249176d00de01b80af1e0e001402684351ef232d43318731084a083c10d82251f6a01ec7ea8fda884b0014362804d086a00dc7bc8cb50e6219fc38c83b3075a5584002804d086a00dc7bc8cb5015e0ecc1d3950104f6260c33f956f02e605c40e380291e0e012cab440af815e3de4212874909322a6c7914749a01a3fa2212c04d086a00dc7bc8cb5084a00143988c48884b1cbc02640af800a013421a80371ef232d42e085b5015e109477d84b50cfe1cc436281c51e0a1c643a484c31dea0acc77e872f16163604ab5820d1e011d26398872f1d7d10961d383b3039a09ecaba804c815f3de4057845308b23fa2057c04d006e001421a8f79196a198c0578f23084a083c10d82251e363c649238f1e884b015c7e88f2100fe20fc9c293fb0c422a6ca0240af809a00dc21a8f79196a00141d983a7015e09eca8040afaaee013401b84351ef232d42e085b5096a02bc0b98171038a05b42128d4918fe2914014804b03b23d740858d58884b083c1128fd71f6502beabb802d009a015c79f88d911be4e144238845229602bc03f820f2afa109428e810d0e9255faabed57d1e8155fe7aa82671e653cfe2e080370b6a12d4abb804d086a3de465a80051e7e08942e080370b6a12d45d3557d84ce3ec279fcf3f0b760eb4a56957b8fae2032abcc91d1fed491e3988fd58d0a491c35a87e108ed3cfe02b802d2af2083c7d68fd511a2212479f4fd582e23f540b793fb084a188428e87bf0e9215247ac814b02aa3dda79fd14b04ce3cfaabcc17302e23f540e2816d00fe352463f8a45107e00a49c2804b03b210947ac81131ab13f5e7eb921d0cbe3dec0aa8f5caaef01341209575886a00dc7bc8cb5000a54062e085b5096a540265ac5c102e216d40b9816f1e523c2c8048fff08a655d465a82491f46071425a847915ee00a40258f6702aa534a65acf291e1640247ff957508a617040b8816d0b6a05ccabb8fa3038a12d423c8cb51b7e2bdc014804b03b23d9c0858e2aaaef55d402b8453005a086c03f883f108e452c2b0557589323fc2aafc1551f09063622c955f031955ce3ba8758aadf071cab54f79a9f23de2ab6c16d02de06d2ab5c663076216fc36294ad0c9a1f743eb8758aad33d7c0ad8fda9ef300dc7bc8683000a198c20c85c107660e9c2da84b50d8a1cc4382870104f6071432694ad2ac71dd4402555fa6f2505aa7fcfb51f623e3424c82491b7d3de601b8435009a3ca478590091f723fc402a820f005a126422c807f107e20f49c280e727f6188449581f51ef23d22a7ec2251fc1534ea238f84a51f113c7f84fd1805a00cc7904dcb9b96377c5de82bf183d377e15e82c51795372e5db8be305962f52479c21b044a3e4201bc0050d8a1ccc01b88f329f90b3e7fd844f1fdd06de018802d1e31063610d818c806f001401b8435009a3ca47858ff1005a) (ReplayFast.packedGroup 6 0x1a1415381fc9ddf01cc2b94e0981160e9c1d88f69065e09b424a42a5800a0a940458eee962f022c2e083a70b6a0ec444e82a51c1219ac3df826d009601240f084b5065e2c5c777ceef1e192c5e39f8b170fb65292786cf0d1e163bf410a8f009ddf38243df800d24b93826152808b1ed238247808eef1e5a3c2a704c08b054a3da47048f2d1e95382604582a51ed23824796c73f1e593da67b48efb1dfa081c7804f2d8d160a9c4994f0d9e1a3cb27b4cf69043e084c7c64f699f5a08247c84f4b9fc2088c7c84e0984563822796cfe1042e3eb2786c22b04263ee2777c22104563bea704cf0b043e3e8a46cc8d92011359e335827903c5022e045816d0b7616d40b78089036611c4239861e8117022c6b380451c123bbc7f08fa3040e3ee2777ceef044208547c64eef9f22082c7d64e09801a0104a1c80369acf022c7048fe11ace32547d1820711ba3ee26b3c08b1fc2359c7e6820d1f7138260458e091ace3bbc7d582151f813bbe11382111f59359e0338d669c13022c64a8e090442082c46e8fac9c133e4410a88dd1f19365625894209acf539c01b48d991b23ffa698c7d729d5325602287be962f1cfc331870491a31cfc33193fc8117022c020800d1e4e103401b4849874e16d438387050cd220120ebc17102e6190c322802881170a94045808100ce350cab28fcd03ae3eaa045c8490cd607943df808b03c521ce3438718811709e401b8321011616d42df85451a86130401b806300d20eb41d98067056e013c0b6816f1c1221cc0d944c18b8216d425a803700c601a47e48f3d1e3a3f147e384c3098121ce3048c9490930224040846f08e2019c7db88490f7e40441088fca90933e8410590108f7f09b4a86465f8086049229cc66d295110d614384348973015c019807f280a20fc41e84c9098e4e149fc948b0f7d10d607381f4854b05bc0b6945a83e72d945dc80a717dd0016002901d201504f61d983a702da05cc06080c5009209f206ac44f282902ae0b88173038e01d401440058156001479684d707660e9c06f84d70b6a170425980051e5a05b40b980d50082030206ac16d02de3c3406a945b1fc5035609e8f4b1fe60354800844b00b602ac7d284d70b6a170425980051e5a05b40b9821f02b606947b48241008e031a06ac4d70b6a17042598ff3027a3d2c0558fa5000a3cb406a942104820104786845900a2069410482231f7607cc80b41a58cc200fc43993f6827b04f47e7816f031b0aac072413d8156001479684d707660e9c15c80df84fa03562e0816d0b6a12cc06240ab800a3cb402484d70b6a17042599420800b027c06a8f4b015600147dd40ab827a3c340f380df01aa3d2c0c68213248e3f8c32f8f69015601ac0aa8f8681570354055418d89ae17042da809f097214e47f940df827a3c3401680d51dde059c7d2818d202e117411180df1f76015403f81a10349037e06a8f4b013e00160b9816f00da001415280de831b3e947f9813d1e1a00b406a8f4b08b20634a0b8fcf11aa45144228fbb00aa082403f413d81aa40847a540d589ae17042da809f097205c40b9808f01aa3c3409e8fbb162e130c80084190d1201a49d68ff308d600e424c90171cba234442480ad048210d44d68028886b05b4022933f08692c5e26b85c10b6a027c25c8ff30983126461a413d81aa3c3404f80672872001206ac4d70b8216d404f84b907660e9c0b6813d01aa00dc14080751fae40020f9d21d0d0a16ec2df80751b2a4eb49ca84670aed0356047813d005a359c02880cb0b7616fc0b784c10d160a9c92788d718563e1c2be900101aa130c48e854f11be34c458b8131105d04f67dd81f30279359e2088ff2827b04f4260c4591fe504f604780511f76404c7c3802d09ae17042da809f097252cc41f883d270a4fe409e93a3051a40047e784c11ace12647f944c1805a0cf41a38fe30152130480b8e5d1fe5130634487390fae1ad47f9864f0981404e7dd934d20264d8ca59501388a6117480090172892404a9b1c83d27f205c40b793a3200201cc0a4534d9f7607ce1099247041e08247f18fcf1f4a199c39c895b0fc2404a09ec1bf1096039c0fa81f301a6189c09e800a9faf130c7eb533f84163e92923cfbb042e405a52ac06f14a937562298dd4a39f1a949fd514b8ca2085c34f502180c64dc2806cfcd08aa3f1a7fdc45b1fdd3f6e7a484511e853f5e5b78bc3014e30d27ead33f16f13de609c8f80992b32547d982111ffd38267a482111e753256704900909863252704c2111e7e3ed264ac16d18fe3d9c64a810d1c113cfe22891ce9e4f05b40b781b09e2b3c547d582291f713c5610782171f99352e6a58a869de71f7c4024ebf90222ed26a5c5b50b76187c0b78b7d174204dc0b78b7d0b760eb4389880d173a2ea4a6f80d11e692a1e0b6816f0365253ea658f2883a700dc0068eff129e3bd40368a87074e0ecc6a582811d7e3c34779824d00de3c1477e806b1df205bc66791d31df6074c43880e7026e153275fd1d32acd352e5438037129e3bd40368efd1dfe352c5438037129e3bd46a1806b1df201b477e8f01067a2e826a5c20d1e02350e00d801d0cfe55aa0bbc6630cfe05da543c037129e3bd47798a87050e350a543cef51dfe3c2c0368efd0422013c0378f050cfa07d4440889b1a963c340068a871aa31cac1694d4382de))))) (q (q (q (ReplayFast.packedGroup 6 0x51549c293b7127a079c12480eb0d3e1c6c4244249891e12c47e493f11f89079e0458005048209e448d8f8e836f0a8c48d41418482031a09fc5f70cea195491c93fb0906522a047d42100d712c47f6402f80663f12016c00d26e1002e2218f87001600bc00286c5006e01ac0368443009e022c09f808f1e463ecc7bd802d00fe20f407384bd28c60a1c4399004811f022c01b804f0886002c036806b000a1b14017808f027e196c33a80cb011605bc016807f280a20fc41e945501ce4fe449e81411ee6100c25e41418cea10e42fb841309ae0014362808b02ce24742a581b7097a1534143814110e63bc42438ff6836f022c7d584f31f6104fe7ff8f291f723e14016867d123e01fc80d883d086a21ca047c02f000a1b1401b800b00d601b4221808b036e079c0478fff1f723e1448f88732035023e221800b036e00dc027808b011e220ca2a8fd100fd023e0458443001600bc0db81e7000a1b1401b806b00da24cc439808f1f663deca319004811f00dc005806b00da013c045808f027e00b403f883d27f209243968fb51efa247c80742499eea24747e941e7806e01b4027828703ce3ffc7d98ff9049212f20f3c037009e079c7948fb9005a19f49c641e7806e013c0f38249097a3eac3968bb0849300dc027816d02de2204441889b28aa01fc0168f1d03621cb41fe82d483cf3c947da802d14c612f20dbcdd5201211547fc402f800a1b1401b800b00d601b4221804f0e6606dc017871b006e110c00d801d00f2022c002816d2aae193433586f108f23e1c4a78c7d1a8e029c6b941b7800a1ccc38d808b0d0e04fc7ff8f231f663dec7fc9005005a11745319462827f022c047802d027e3d2c7dc8f85123e406a09fc67108aa01fc41e945527f224f435193c92af23dcc7be895d1f15023e7948f171e363cc422a891e805f00dc005806b001a023c0168f1702b200bc78f408f811600dc0278443001601b4035871b000a1ccc047813f1e963ee4a818f84827f1c6c01b806b00da013c04585bb075a115433a807f107a515407393f9127a10e434f880d0ca61d347de8f890276510a047cfff1e463ecc7bd8ff9005a117403f883d28aa039c49e94630d4640143e2874d2005002e221800b011e04fc7ff41a1874e16d409390e0827f3d0c7e3808b1e4600147a694b3107a039c9e58fb31082226c3358037001a1b1434581e71f8e022c7fc872d1a962ec2047c00b088600dc027800d0116023c22a8675034201c40db802d00fe501441f883d108251549c293f9113624f4124804f00e23cd448e8f4f1e7a19d4002866b003a022c362813f2822350c91c4249806e01c4002866b001a022c261813f1eea3df4362868b03cf1ccc38c828703c609046a8413f809e0014335891d027e3fb400e808b000a3f147fb86c50e6650443d595170e56366209fc1e711ee19d4002866b001a007404583b10b7e19549e493fb28661c6c24787cb04920794191813f0eb21a8209fc01b003a0e9c2da86c5027d09263958fc0836f19d422a808b02ce3ba478981b7107e20f49c293f9282a10e426384c909863f44a478f20836f3c5c47981591e3d06867e884550cea00dc027808b00fe20f49fc84390a9201e403b816f029902b632a93fa811f00dc027808b1f9a3ca47a4802d1e9601fc41e80e7011e3e140388fb90cfa24aa047c0051f9a3d2479480370016110c03c812f00ee1a2c047828712661ccc796408f800a00347a5868b009e19ac00d801d011e09040f1408f800a1b14047802d01160e9c2da807f107e20f4420884727f2226c056891d05a6123c80d871b027f049c380400b888600dc027808b07660eb40b79413036e3e1c03f883f107a4edc9fc84250826109c14382b700e2002c7e68fa31e523d247c281bd049e0924047882b0c42333c09f84388017104c01b804f011606dc03f883d10964fe433a843903423ce478c8f6f011e034c09f8143147e002a0d0c037009e022c03f883d27f219d421c8413109620fc0de81a11e7a3c747ba808f105604fc06941a18cae022c9da867502ce06843968ee91e2612e479044259ffe3f1c212891b1f2d3e1e7a58fff1e9b116c7f44f4b88aa4a3a213c4431e5a06dca098037009e022c00286c50e66109c8068fcd1f8a01fc32a883f270a4fec38c848f0c5e54f2213c4431e5a0014399808b173a504c01b804f02de3d2c4a78d4d19a209242138f389e970afc3958fff1f463fc422781a49e5b022c0b78ba916fa2e746a580d117623cf47a4872d1e8938265cd82bf1761359e36286890e661c626a1c6530e9a3d32479c07f296600ba221c3ad006e01bc1d98075056e022c00286c50d121c643998d4a854b3ed41468f448117001415284430116359c3358d31006e003447981e506423c540388d430452557c7b34d438886022c78a8d671a6200dc0388d429acf359c7e682231f1d359e114821b1f45022e221808b03a63bfc7858d31043a3bea6a1c4431eea3f341118f8f0cd634c401b800d293a05547ab48f391e608ac1148fc091e753f47e64443888623cc6988d43006d34c60248d6691e7022c4798eff1df652b404582191e0216ec1d6957a91e734c47c788f3295a1f847d04d31843e086c7e094ad0fc23f2a3dfd5671f563e3c1048efe854b001415290e11e5a1cfc331808b0d0234c435a8f690f9e1efc0258e089e5b) (ReplayFast.packedGroup 6 0x19849fb408d82da05cc05f86f70181002e002800b011a11240bb408d811a03b4045800502de093c0b38d311f2e3fa409f804f00a2507c7a141d787660eb49f9413f806201fc41f938502da05cc0d2813f28bd059e12782d302ce0eb420c80ed01560ecc15b82d303ae002c002868329550b4e0058005083203b405583b3075a01bc15b8683299902360468fd1011a00c40198f93000a03b4148c16d02e60a8a046c24f000a002c331808b0d8a1cc433f82910e021c0c24784b1048209e40468005096219fc39886c500ae022c38c828705a60acc0d28fed1e82130c5d442d38116015c03f81a5107a3ec40738274811b015c03c808d1f2601fc41f883d270a039c9fd8621280a130c38c8f39050e0acc13a8f8c8523001412780ed02da05cc06086ff017d093e002800b01da00dc00d86630cfe0074362864d0e620ec42df94ad049e1d643bc877503ca504c381424f8036198c33f801d0d8a5342124c01b003a198c36287310cfe193435985bb075a4f8a0dbc08b000a05b40b980c1017e123c12082791f1e19840d0d3fb26f24fda0a0c177000904fe247814081db003401b80050016198c36287310cfe03b43628013002a0682076c70101761c0a047c661248901ae087810d16c900be2478241018900b600693b0801701e4005802d005e115422d94c91ff63fa409f800d008e252a029c931123500be016800b000a3fc422c90091b2a40442278fff001a011c7b3815501da3e12016c08b005e3f347f8803300a63ee40478fff00d619f402a807f005a295c41e406b805e014c7dc8055001600140358d311f45023e01780531f7201540058fcd1fe200cc045800502da05cc047800d00de01ac7a4807f1f4620fc41e8279270a039c063945d091e50ea047c419005e002c0b88173011e3e8c077c1c5009200a2047c00b00a600bc7dc808b00aa3fc4019807f107e4edc9c2866100d61f240ea8047021e3d9a029c02f001605bc0478419015603bc02994d281df00bc0058ff1011e106405580491f461984019808b02da01fc0d2883f04824e149fd848f0189023e002816d02e63ffc0478fa301d709e402480be811f015c7f8806b008e3d9c33080570066022c002816f00fe056c41f883d1fc24e149db93f90f9214840ea851d2032404417d86690fbe1e6c3a6901b123a534a035cff10cc200cc045816d02e601fc0d2883f04824e14a5080c6805f002c002808f01d600bc00580ef00d610b467b8fec80d70014035800d284103be075802f0016022c00280ef036e0034027806f1b2a3f241488fb4836f03bc075802f000a06dc7da80550492022c127937105233d14531892c849f00140dbc3b3075a06da124c00507660eb47e481b7aac2359a09fcd95000903be005802f083202ac024804700ea03ac045800501de3d4c7af84b10d8a55c43998f3300a20694120884881df022c017800b0caa03ac077883f270a4edc3e48075083202ac0248655049d03be348807500fe55c4028887b1e8903ae017800b027e06dc00680ef01d655c4124424f83ce5572124c72d0092011c20c808b000a093c7c98f5b1e82195c028807f107e51549db893d03aa1a7c18386731fea09247fb424f801a0124023808b049e05bc46a884500fe014402994471e69093e396808b049e20fc03f805100a63cd40768f46849f19543e4808b276e093c49e945500fe014479c81e71e65093e9db86550f921474045800527921a8c33987bb049e3d4c7b681d505f61d9c7b58669284d093e04593c90ce64edc32a87c90832001429081e71f523e9c124c6c50e9a19a4a0840eb801604fc0db800d0092011c0458f8f1f8a03ac7ab81671e7a014403f883f270a4edc3e481e7821e07520b3c16f283d03be0db800d027e00bc04580ef00fe01540298f7301da3eda077c00b036e01240238013027e00bc04f808b28aa24f40f3816700aa03ba0b3d455127a20fc9c28419011600147d58fb11eaa1cb436286890a424f247de86730cd23efc3a6864c81df195c045883f276e075448d83c128aa24f441e80e702ce0c7425e8eed045e0a4407741e79f263e3c7c686550e5a19dc34f41b7827e00bc20c800b011600140b88173015606dc24781e7049e01fc41f883d270a039c12493f11f263ec40e2892d005201bc7a0424f82e205cc0278055005207147c641e7801604fc0db802f083202ac045824f03ce01fa127c005091e022c41f9455270a24f412493f1063a3ec20f3c17102e6013c4c08028836f5084005413f80160014047c033006234c47c9402f8016022c002816d02e61b14017813f005600cc047872d05a5023e0478004827f01e4045800502da05cc0f3813f0182365405f824f048209e446a81b70119093e24780ad00d504fe0f3808b027e20fc03f804f049d04fe396809f011600142e0816d0b7616d42df8173270a4edc16a93f1091e031c1208279123604fc7ca42d5811600140b6817305a7495c151c279017d079e002808b001a012416981e7091e0a8c9c280ad1fd201ac7c9872d27690b4e024800d013e022c2e085bb0b6a16fc12082a3270a4edc48d8f95027e3e4a151c24f107e01fa127c17302de015c02a80511ba5079e0b680c4827f1954208808b02ce015c33a807f280a20f4a2a93f9127a10e409f87f10fe63bac0de8826805f022c0028fc700ae19d4017807f107e)) (q (ReplayFast.packedGroup 6 0x24c692d83ef29e124b62f5818e92571224245823e923f0f9c1f28df0923b0bd41da491b82860652486c7930cdd23fe319862f0f710c4e1ea831291ef076c13f48f3a68e100246cc01f029d23563a9864c91a712c428248c180c6075a44cc47f08ea01a49ca488d846a0f54005935904f521fe1cc829490f7025c11f487990e60d12425c2390e31211e0ec827e862709f418983b4908b204c40b8ee09083047c0c7483f8e2e193241ec75b104f163c2a147f387b602f414047f190de0a923d4c04912e11b0e0a185f903311a8e1ea811f017a063a338c58f023e150a330c3af0505196e460888c81af112c06b43518bce0d42310c677229512462d084908acb0f1caa342438782090a2b0c211113107ee22b81fa8a9b17c49ae41418282236206ac05701a9065e2fc8196811b0234a36454b87864932299c7f30d8514861e3842485470f64151429387960a4a279c03f28bd09d60308274898319b4aad44bd807a148225cc66703c9121e10893ca88c3106447f405f80be2472221c3d32a4d10de2f69536886b0fd421b880c884f537412944258bae5562201c5d7088e55621a8cd310cd6079408e818e869f174408683cb02fd0cde2ee84fb0c3d0c7609b933c85ab4f840cc42d38bf204e40cc42a58906173c2d642a38f0a200a149c5d903010a4637f93dc849f18240dc42498bf620341f19263033507d63d794d083cf0fec303880d0e1e53420ebc3fb1f3d074e1f282bd045e10041cf8337052506de33486a083470d441c8834e8343068c1fc80e483171fc43f9882682cf011c0c59493294504fe02a84bc825704ac09f8229042e453209fd155041e4542095d02d205e084481d40efa27a4534104902e81d704e409d8d0a815f45a43e29166815b05c40b980ee81571cd46ac408d88aa3d32017d385015900b648681f480571ec492c400b801600b40158f08805b093c045817102e602bc01681c7130600a2016c0af006e05bca0f80af006e093c0028291005a11240db8173076605c41d682b7005e2a6c4c5898f005100be045802d0892001412780af006e36541489421091e05cc0b680bf048206dc0468171015600bc20c846b1fe23fb4014872d139902be015808b0b7616fc034806700c601942ba83ad07660adc0b78b9d16fa2eb409c804d82563dd2016c02b1f9600ac0168037075a019c1d98063056e03ac05780690b7616fc032857502de0134680812b9ee60a3479a40eb80d216ec2df80650aea05bc5ef8f79170102be016803704920012016c24f005600142dd85bf1b2a0a440168cdd00d2019c03180650aea000c055867f009902ae0b9816d017e0904a10848f000a0a4404581b7005e0a92016c24f005a020a017c661034100b61279421000a05cc0b680bf0dd60234033806303ad00ae01580af00d211a409f402b815e1064005808b000a05b40e98eff005a112423084671e0e3c2c781872d0caa03ac055802b008e012477b8efb02ce3c3c334802f12721a7c33986c528221d34788402fa70a4edc9f8802f01d903ae78184671e163bfc2308f070e5a112477e86770a664f2477a893700de039c3448a55272a0a1c2b281f500ba3be2016c0eb00160014057802d1e162274a64402d83a6198c341802d011a1ada075c00b000a03ac0bb8f0a81d7002c0e9889d1e0e3c0c77f80af01161cb41518655001a079c49c869f0ce611042b18f10815f2274057800b025603ac0e9946d1e06195478286751dfe022c783872d247224e415181e7a76e4e1432a802b008e01243e48ef703ce3bea151c00b03a6022c002808d1af102be09580af027d05064b18ff9089a3fb2057c89d01d604ac1d983ad02de019c03182b702823fe47a18963015d0506045812b01d622740a083ad00ce0ecc03182b700ca093c002867505463d1479d8f3508a21cb448f8f4f0d8a21cc0468f1303f63d02151c12b01d622741d680670766018c15b816f015e11342288fec8283018c7e38fc91e7a11449ff40eb913a03ac7ff800b1e163f34095808b07660eb4804813f00ce018c1518fdb056e31fc65a413fa9c600da095c0eb011605c40b9844902560504237824f027e3f347ff900905460b4c7dc81c700524dc43d48f4885a70a8c9d785608547019c0318fb9275e3d22127c00d008200da09fc00507660eb41278291006e019c03182b7011600140b68173054600dc260806317622e74396813e849f022c1d983ad049e00dc260941300ce018c70482b71739093e224808b000a0ecc0b685bb075a16fc0b980bf0182090424786eb036e093c033806300ca0adc439857d0006195c0d082a59fd23fb47d893af1e81093e0b681730182123c05f824102e23374127802905a619540d082a500f50b4e7f682a58e5a2742127d371049d068601f81a0836f3e3c7e2803f036d093e0e381d6828303ac0058f051e1611e433a800b03a63bfc22481411e05059e29083072399050632a80050962022c0b68d95018a01241208efb01da4edc49c887e82570014399812b01d611e2095c46f0256022c01b80631a9504ae0958004827f0a947e4412b80820232075c0050e62050400286630cfe498433f8005001611cc78181d30892022c0b68173027e03ac095413f8cc65262095cf011df600fc33085c102e20e9c2dd83b10b7e0cb4787944f10f2234c3e485210a3a04ac77b40ed807e) (q (ReplayFast.packedGroup 6 0x35428a4c00f001a038246ad35f11aa170a79ccf390456452289fd13f22b2088c79c548f8df61e044014fcd82de3f32a45c3d312b619943318802a0370fb41ac82ed203551d634b923ea8db03eca33c75505f1518e176945f87da406a860c3c30ba6430243fc1e906ce21fc986492d87b624b2a2ec20b21614016302946683bf077c802415d82ba0662a2dc2ed27e151261e98dcca88f0ee41865443809609eaa1dc289069150e60879534a86721a44568f10a85b08bc1e088248fe71bdc3f94f1185da0d6c7885427878a1ff2a0bc35b0619236e00788daa82702dc0c742ff9112209417f82548ea31d4441f541187ba558aa05c35711e550161ee83b4a1c30d5c87053ff8bc612ea9f9c27b0d8a19ac38053f18786405c81653bb87f605bc9b593bb100d4f8ea6a93e1803e0064071533d8f624cf29e5c35b06994f263b39534a7771ba47b553b591564ebe42d854a906f0f0c0b4889f114a22d441b85a30a954dd69ba854aa7470ed40e682eb27370f0c0859391a03a152a9c6c3c3205a4dd4862430b85da0c2a9b8c647004e0be29b1c01f002203027e2c7511f894d86302933c85230f741485359a6c240b29a8c3f3269b0e0c2074dcd8bca373280bc113202d4cfe07181a6a67b160ca3353378de62002262c413098922e6a8888b8a51f008400980bea49f17a492752618da2547a7e6d36b1f99495e1e98804a49f1be4926c781100103662f493dd100a1b9c37c80d8a48f044c922c767061948e63c188009aa300340714425a9b235442124fc58bca1e6a262c061098a09d26a5cfc510b9025e157809687230e440978d4b053148762c787eca39b0fa4200429b8cd60a6a8e2c23526d245a613e80490971455611192aa853701140f2429785360e4c14b51518cce09fa8a5c4f9096d452610f9148a28b4e5c2de93eca1c340c446550c58226548281fc7870eee20fa81dc5d90a9540c6aa88400a05f1e1c3f6502d8786174c089817ea057010c09146c387da1b0a810c1e9250e1fdc944501d90ba228c184501b828617e41a693c70331406616d939aa02f4dd418650138022006404050118f0e19324b6c5d9079625b414947738092475a3b7c02100260302311c7730c461dba41fc715107d403e8408729210940360068124a01703247f440f1830a03c2804c023002a02fa3c8c3d90f22179440450058bc612ec2de8544a007511c9fa50018b6e069a7ffc16f29793fee38982e8847708ec059809c9ff30f942004d3b8cce19941984a3f947e04ec09b8d3a9fef190431c87b89feb19a4381495f9166257a7f9d2ad244e094487b4feda78e0d227f4c32b1f82078a7f1cfd3096d3f8628885811fb7178c29e4e99879a4e6a4a6c94d056d36661ec94b8908b21146cc8e989faf178c9dd4097812e531a7e9d4e70082005c05f4fd1a6d63f3e2f6816d29861b147b54fcd8bd24f743738f6a84bb17ac1eb825c9f9753a4a73818e9f931e8c8e24fc790d23f1642a8160996b1e2c65a40f19f8203c41954ee58eb63b927e0c32b0cda0cba7dfc22f12613ef61bd91569f77175436987fc9f7321b41cf415d90d221540ae4fb792560ed27dac40f07e606ca12ccd5104b13ece335936c9f630d8420041ef83e207bca574fa98b064d221a5cdd306953e9e35887ec9f4b0dec8624fa38bc612ca7d0c3cd05c6103a7cbc7a30a1a050c2aa42539aa2094a7cac22124f125b6431896c9f270fd42074f8fa0de4164110907486730ce445a425790be222c12b4f898c0e4d7a7c3c7a31ef3143416ac5f905a91d1e3a381649edb174c7b64f17a9ce010478b4f5f9ebe48c499b90849ebf3d7c10b822324293dd62e983bd1edb04340bf4f6b868a181c3438eec862f0f542f6843729860c9418b9519031d3d7e82d820b20d93d6e1f882d7081d3d4e00a802702493d3ea748043003204927a6c3d50f1e1bec4014f4b802e061a7a4c2250452083c9424f4787964d423bcc5150f5a1de44b84f458d8a0c4a7a1c44d2149230603288c09e831cdc23b496d92da1ff279ec06502913cee27c94228d47179c3514f39a05640c4110903a9e5b17641a7810d1e593cce09d91da9e63146c2e14f2da66a54d26a9c3cb1aa64d42792c8a910b13c8e81f87f720793c7e0f4836520dd3c76032814e9e37019403181a69e33019c9e84f17802e03024a5c3f912953c4e1fb93529e2304dc1a648418bce2102787c00d030d3b8e61588d7030e01c42bc4845908a3b8a783c3af06653c0e1ec8eea9e03027c0bd466187aa1984195494b8e2e1c544a54efb8f0a10da77ac6f704fd079e38681e69de31bd4a614eeda6be049a772c1cd06593b8e772881d1dc53bae37993dc9dd31bdc13e4ee18f121fb274bc1cb12b93a561af8ac09ce712749664e098b5e51d26f8c3a90655375611c83b4925b02f44964dd38f420d1252ac0dd14a9366674a880f1d2d097608d825c9b2b4e440d34d6780da038a6acd52b1aa3222c42f41d390d64d1443688931186074a6a5c0cb03ad06260c480bd2a65350e3ca832e9a0f045408d802899ef1e541984cdd8da212ca667c5fb27d532d61eb942c98ff1b1413e4c7d813e54aa54dc11f0375298e31794ec9097212c1da4a57875e0e941964a5581b600a251fce730272341a4b8c2f50eb1258e17a877927b125761798028929f1e243f2494b87aa4d4c9b582f50c99) (ReplayFast.packedGroup 6 0x42426c3d5b7186535fe2ed944b0a7935d661784e5187935ce35780889acb566ca714d3b879a564c20747fb8ff641a484a820720ed1fee3fd821f0426488a3fdd24104124a1a36dc4eb18490cee04786630cce1abc3eb87cf0faa0cec04486c188561b0410f95c28d831fdc934442b8fee4b9a210c7f725350cee04786630cce1f5c3e786810faa499c9728247040e570c78c9298848f499c10f92e4811f198c35586670d5e18c432787d70f9e1a043ea95bb1aca123c047824701122ec45d295c52b86113c5cd86d5035e4cbc98c842b0a464eb428e91bf067300648064247879e0fd420782d70e31023eadd808f102a2eba047c7d50f9e1abc35586632b7635946cb8d731b161f543e786632b761aac3eb86af1aca35e4ae28421091e1e843d88d691b26023c3fb813b0112483cae1922d089e4c62047c50d0be2172c3f786630cce193c997901524d24b9c3fd808f10ea251419d852911fa245419c86c1048e1b6a19dc103060234ec6ae43399212153419d8338811f143404781d501da14a4176824711fa242445a833b0a9935ce2f1853d0b7a141c7d1442b8fee499c972803f289e4de42154d659aca35d46b98d791b2e13946bf87f70a124c8a6bfc509264135d66b986d3102a35dc27387b11b2213fc92c8d87085e4c4a6b9cd81102a35fa6b2d5c11af235cc3698d650f6235d26b2cd65035a04ec19a920eab8357045d355c5a60e1fdc98255c1ab822ec2ae1d0b90fee42eaae0c6d309ce140c9904d4f8dae353aadfc17d2b7b4dfc30755bb8f9e198cadb8bb4ab731774a3b861eab6f0f4c40149738b8e17c44b99534ab6b17840c753498bb615fc9a455b39e8e529c0cc55b18a96529c169558d87a63baa179c5cd0b8e2dc4179958d16ee56c45bc944910422da2ad8c5cd2b1a206c5bb55af8d0650faac6c5cd05e6171c5b8958d0de648e45bc85c52a3e207c5b455ad81a2498a498c0d1126156ae2c381b2a27f0f0c0bf4f399e7244fa7e7c3df1f9d3e5e2fc8f968ce31e2c3384f3f80b63cfaa47c3dd291d246e1f6891aaa9b0f0caa655a98766002c36883a70501109e1e08426a8f30a1ca3c4403878e100aad3d5772582420c10b9276ab4b08741029292aadf55bcab855a3a13a115c85b55a1878e0602113c227044a0864833559fa102082493a559d87d20b4aab2d5651701566e00b800d017d48ee91d8572ab33088c1049292ab2f1e240ed866eab2b560cac2d09d2b0a42daabbd577216e0844839559387520e841965591840a086c8385587838a561aac7c58f08f90bce2e585cd16f5046600882f302323fa2420c3d7108155f6ab7957ca783144c9e0558d8b9a17245b6558b80fa058aa8cc45b25f51e4637a87909e933d24a8c5589877a0602ac1d5832606113c98b5587839209f2ac2c44d214d560e22a845b25e156062e485c71d0955fe2e485c71c0155f69549083043e48baabdc5c90b8e30daa99d533174915ee334857b0e1155e6a8b8c14aaef083c1149296997717342e485c7197555d61ec9543101155c691792770412420a7a4cf492ae20844113906eaae33d2483a820d21253cc61798f309e5f18cc7974f3185ea3cc2683c3d71d2e0cbc19681c51a0d55beab79073040a4192ab7c21b041e487aab5cb7f16ba14845c5556993160af44c253c185e64f02ab3c1190a8949563359254942718bc5094101829a0402ab2cbd30d862f7aa88c3212a2132f62e585cd0b9232f2ab1c5cb0b92310229bc53f065214f2298c5370a6155865d28c1305822f5aaafc331065e0f540f1555d8b9617342e38cc89ce739cc970555b90b61482aacd30f263e11548574a15942a0012925c3d52495551e1d0832aaa7b01a48c3553790ca06627c7d5372a8e54f410582231f1d551ea9b822b042a3e3aa9ed05d042e485aa9bd5372a7a081c10f8f8eaa7b4a141049092aa6f48fc910821320cd54ce2728ba6aa4f549ca99820b044641caa99d065042e487aa93d265216e082494b54fda9fa2e1aa90c3af074a0ccaa8cd51924e249e4115906caa335464842821520f5546610b821325553c1e3338665284a09fc13e80471e0d545e5ec82bd1781534e3618bfe9a8b534c6a255118646150aa81c5cb0b923a32a76d34527d553461eb816d12bb4dac4ae83b49a8b2f54a6894ed1a89540631d862f0f2953fe0f49280a9fb2dfc15e8b80a9e349dc19e91e4a9df0fac98654ed85762e8a765c5cb0b92171c76554eb86ee0d845d04d439f82350aa6fd1e5210605548cb54d3a9a62edc1638b9ca9bb17c42a854d986d22ffa46cc01711b1534e15e82c11735534615d8bbca95340b4a5386c2a0230fbc0b594a88eef1ddc80854cd87f63f3291cc5e52471532e05386d704ae1482212c0a70dae1092a64c1e923b1531e1f782d2852b0aec14a54a382de528c0d354b1886e52c4a6154bd8cd21c1214ac22f052952d6a7d9437096d49862da9261011552ce2f2877b10094ed60b0885110a622a442d834d07163db2788d3b51e2152be09c8fc705a552ae3b393f0a9534d1445488b5032a0a3c1a447e58cc619a43f2537181ee0ed2776c16d1dd91d469b887509ddb17b4776543387da50caa52c66326d9528ea3683b49fa30fec0b683df1fa152861fd949daa5e053aa4cd3e128cd524e1f290e08403018c10051d7a3ae07943358802a2b30104a114d51801e)))) (q (q (ReplayFast.packedGroup 6 0x29262f48804859f0b3c4a3893f8836107449f49478832251c84e90a7089642ba4a3c419128e114c22c92f0928f106497d844f261d0b3e20c82cf1e1125162ee9548927f186c30a85c2927b116c7a141c3803a005404141c18382070c41248cb83761dce1e6877290ef106400e801509fa020423b487591d2127a438c85d1202149a425c6190f9317fc9af46598bfe0cda32bc04108fd19463438735126518e631786390e091886087810b190113ce6ad810d18f5132635c8f4112b5131658e8a2d01a22a3a06bc5df24ad01560229182805b085c02a802c80b7016c26180d68873016c26193d28847143490c953483a34e0430741bd809651ba0c5c9dd0da626c2076c1bf0989016624b8659239e13d201fc4fb0e6e0314310803f10ea40a201fc62109f6031401f861d204d00fe27d80c50c4221dc39984fd0e361f0c01f805910e2062c88c90f5222219d410886550d3e03b449b418b8ca20314438861d0316084433b869f126e4454076c21100c6108c007808280b300fc27e87c309f6031431088770e6621c427d80c50e3603b487a90cb00b2195488840ed8e3619440de90ed218e016602c80ec837b06f430e90c8837b194438d805b01da062e30e90f081db0844146802c807f13f43e184fb018a188443b87330e36212c4658871127a00fc30e90e2807f19d420980c509ae06f410e86570d3e24e449b9385276e4fe40c580ed04963cac865805b27a610e426384c9222200fc3e4948909e503b66df8c891b8207449fb80ed0906175c1e1803b2046128249ec8cb2232437c125821d1a8d21c6438844d0c3a4432465c067230d21de39d902510eb13f4044484b80ce0acc49f462189f6031439b87330e761c6c425887521fa43ac87f862108b643e2310c21700aa188449e945500fe00cc87c487589f6031439b84fd10ee21d446582291749232e27e84fb0e6e031443b887510960314879820f174921d622a887490ef13ec062873709fa21dc4388689068650fc00b925f11963ca488f86170ab9232e22d910d0c2e3c842ae487789f61ccc27e84d7177e309c6128b6b090621dc36c8c330886304c1638ba490ef175c25288ed10c61482425c4fb018a13f4a34884b10e3187488a484b89fa13ec39d87330e6e0314a34884b10e211545d24871a8d221c488b48758c3a447a438cba5089e443a425c84b224643f488b821b044a439488484c1221e449422787f7297630ca425c2290c3a43ea3b9c37d20311db63b68c690db230f23b6c6d70daa31023a1cbcb17620b1c60f402d8cee00b236ec3e907720bb4200901111851b060868d4b1ed918a60688fbe8c470f642ef94b889ff0fd4406433b826e4fac1ad8fc686070c8c3b9424787aa4d4c42541d594923a545704167a8b2156a047c6af011200ae12381670676198c35586670d5e18c43eb87cf0d021f54360808f213a492498293070e4a00c495b944f005621c497880e70e320a1c15382752519023e3ea87d70d5e198c19d81670d8207540478723215e113c987922d02b248120ead0b9089e4c649168159241d023e3ea87d70d5e198c19d81670d82091c04786670c9e1f3c3dd86232b8642ec8328303007e1c940ea84ff2105188e3ea87d70d5e198c19d81670d82091c04786670c9e1f3c3dd844f006600ac928931b11961c94181944f257a13fe43a8877128a251c311876d083e18a427f86dc8d834b3c848844f00564b6227fc2410e85091e33186670fae1f3c3ea84ff1ae61b0412395c291974c643fb931a89ff232c27f808f1845232e3ea87d70d5e059c6b9802b06ee4b64967844f212113fe0b3833b011e198c35586670d5e1f5c3e787d529860a8c91c948f249e20042ef88cb059a13fc655882119620dac6a64cb19c76139c20f86d725fe1d0c95c4cab995620847224cab86d6073c92086d710423b1227fc4ff1042376227fc4ff1042373a27fc4ff06d620846d744ff883e139c27f92cc9197232c6d28db91b6e107c98392cf06064922465c2c91196388c7428cb11907073ca6548cb91961b5c7108e87039e13ac27f807a91974c1420f8e21039e499a0b3c33b011e198c33386af0f9e232c6418e811ade530c1519239291e200c9278cab1c3e39f46da8e790226073c05386d72312059c8734c8391960cec33186af0f9e320c6be88010bbe20846bb4c838faa1f3c3eb86af0cce198c19d88cb19060dac65c8821247a073c72f948f1002177c6e24cb98faa1f3c3eb86af0cce198c19d88cb190620841b58cb9291e20042ef8dc51a9b073c91e4cb9859a0f941dc87a10f623adc09d90e0990720846418e35297638c2641c2a31865232e19d808f0d5e205c609433b811e1aac19d8c83183e0d7c4654c838d562ec2465c3771ad110ae09d88ca86771f543e787d70cc61abc33386ab011e320c19d842b25c9320ea6182a32472523c401924f19063a247128dbb1cfe35c4749841f039e4922641cc831af232e47198eb11b8e3a8c1b58113039e029c8bf816721b5320e6c38c831aba362c6a68d810226029c20f91ad02ce44326c3cd8706d60d7c70c4d87a59e48f46c381cf1bb6107c6e84d879c8e107c71e433b811e1aac35787d70faa3a7475c8d9b00fa0ddc6c8408f8faa1f3c3eb86af0cc6023c19d8d871b2e022403e90909b2f1f3c331808f067656dc1b28c109b27081c8384d918112) (q (ReplayFast.packedGroup 6 0x506013841d15de190c31e863508321c0c80489dd1c76272c2ed858d0b1616ec3e486b30c3a05024eec41b27fd223671d89ca8c8f181c2ff82cf8366009e6ae89cb12fe2bbc013859b1aba272c4bf816d0bce4d7c3018598804f009c6ae89cb12fe268a013cd5d004e386428240278c8618f438c8d5d139625fc1e8816d07ea10745778635002a180c44682a705420b3c0f183b508de165431e86350d6a009c323840d1f1e0be452693ef16b522363018d5d139625fc1e883f515de103c2ca838327de2bd45ad8b54883b190c31e801d004622346ae89dd07ea1c6411a82d7083a299c71080e1129910760b68d5d139625fc577841d0bce4d7c30189a30b31107671986431aba272c4bf8aef0c6a16543018afd15de35744e5897f07b6190c31e871905ae05b42ca860308392bd640a8811169d299e2f5850493bb22346ae8cdc883b10740c4936893af17d430749a38c7a18d420c801d002a299a446caf50c8618f438c8023002a030444689a293a3177c3e4488d846a0fe43218635002a0f3c16b828104f61b443808e45111a07924d1c9d11346275c40b89dc93af275c2ef8cdd939625fc4ce49d7934627445778cdd139617fc4bc881d13ad337671093cc95eb274414886430c7a1c645778af505ae337471a89ca96b7205440d8b5a99bb106c2ee87c90016187466e4af595ea272c2ee8e210361351e30c8e2094cf1ad45334531883610740bc85311a8d06061e3824d030110961e3842495fb2bf43804e4587a6103a719c41b0bd602f425a4c818dae1592577c18b15d3272c4bf873d8e7a27424e1c2d7190126f632186350836402425a84b7136317a4381499d933a2ba440d8aee933b208440f8b4e92ff030c4bf860707f638842e28e3309fe54bc3d08e45289217a44e889b1138617c43078923121226f409d899c937b15344de4e45818638ee4e88e35902a2772719c97f0c1206ec30380c315fa2bd2718c15b22ed26c627489b09c4717344d44dd9877a1b0257acaf515d220645aa4af5902a2bd26bac3cd1bb1265608582ed273645c4102916e92ff030c4e8950b12fe17d430489a3036620541e889dd1b9a3bec4de899d0386265257ac82115e925e69af83ad074e20343e888048db735d427486da88ab115484d464b8faa0d12061c64b01860ff44bc47479eda04343a34dc590ca567249fc10f0b8e54d2325c0c307fa18243258dc5127e3f3c0dc493f927e030a710c16f1f1137160618da587fa450a6b9c0d1226926de1fd952e931f0f341be8f92925320d4494860e9313219492d4983874a3e4a4bcc6090372009c00e80230c0e1c4c1fd94a1267d070e087833a818737144d18609038627740618023002a563406089b112f22624389899d07ea0f4c4c192610c12030c01180152b1a03044bc863d003a038c4c793a103d226dc9f789bd1ea606cc086834503ae35cc8c749b78c8618d401380150c8e008c0f282f9076a08fc37a827e9353183c9bf954c9313260c31e801d05ba0b6c4c4898f2742029c4d481e9133926a639d90ee838738844db8e231362120c1fa952f138617cc3048419003a00540408983038614044d4842f00fa42920e1c01d002a02040e183f52a5e270c2c789bd0a1a172c3f7860f124624540b4816b12f206a44bf41c3838636944d44e23936e1824711486590ca183a711c419003a005471184f91c61388e1fa952f13861064013801d002a020c4d481c3085e164c2f1898300fa3c147c4897f029604e48274dc58832007400a84d71b8a268c71189b709be26a4718c6b114cd388eac689dd1c4320444eb4e1982da17ac9af4df18bc615126edc3ef2b6137661be840e9ba304ec3604dc59b8a26c26e7c365039e0bb49cd4dc589b626da527c10b02c1248692d848301a2136c931473d9036275a2a3ca4f1036293229dc3f5076904d66f8840e818717b41ef8419003a0054a6184370186063c09a87410e7e020423c853a826b0f7c09a8f928a77009c00a89a9038614ec2a38efb025104d621b94c307be17b4061818f0c6a007400a86471242070c04089a9083211dc39e81349b831bcca614dbb8ba64f226dcc3dd0dea200a6dbc3dd24dd36be81693350a51369635881349b37567409c8fc69b2f1374a604d918bca362e37a951e9b0f1ac40434d7d87ea54ba3f8c5fb02d614343f8959c81870054011958d1de2030a6bbc3df031d35ce013801d297d35c62f48d989a8f17942a24cb985da0d743d1945e996348d4912820f20d52bf60b685ed26bd2bee358874495ef1e8480d493f903e20645ad4877821a56fa0c5ccb910ee062a2ddcaf715f6190c31a8afd0e021b4c00287c8831732c40c58d470bbe18f431a893f075a16ec1d3880521a220326b7c01d002a508401b4cb19616062e4e881c30c8618d46b78cb1127e1c040c580049adf190c31a85ff0c3e177438089d1136e26c40c584dd264135760b685e10f91353616b93769a8f106465c847b003a00540404cb9838626a2585c5df1f3129be3ce87ec94c3298458586d914dd298636986d514c132c627b89a8995708741029296991317f42ba4c8187e250024a3c5df0bfa187a167c5030a0e17743e441c3859e11240e142cf889218d420c8947059e297cac14c7b889e46ca547c6030b850b3e16789470e6e2a3a58ec3cd1f252a3e20c9584859f0b3c2248507128d) (ReplayFast.packedGroup 6 0x7144d28aa30c2a04344f684370fbe1f6c7c78a3c934b18742c880130036020c31f8587088a043c4d286158c2a26e48d88459235126e622784532355185682190410896411229dc1a50b1a26e20d2c1a52a72530c21b83df02da26442ef8013004a04a40d581af031e26e44cf897b0eb6177c585836d021e0ee404f86d10c8a008426b8615096212342e1850b02d626b44d985cf090617ec252947f11ce0e748bd41a59322004c0128123034a1dbc4ba89b9032207240e581131ec606c41e9853a94f30ed4203827a834b25d40128013024626442ef83c314f225ec300861f067a042c3b789b918f626b40e381c5230a463c3608747219e46b402e8209014e107c0d24c7b937218fc00d84f7134a4eb43a38c7b235929e64bd81ad06da267a50cc4f70c3d27c61ee93ba93d313f430f476f8f06150a19ec013004202fc148876e86030a7c9b583fb03620cb419e8301004a0a7c0e381c90036072c1da83f307e2052450c8a79026e476c0f48a3c913b0fd49b5433d867a0c04012829f038e072400d81cb076a0fec1fc814913be27a409b91db03d2278a19ec1c9053e072c0128013065a048c180810b076a071c8c6801b07f605248b9813702760d1c19e8a288fa3180c99e433d8f62469a183c35b06c22a7a180c35b065a0d9451e429f838e004c00d802502de05b41968123029227c41808a1913da04dc7bb8f731ea20cfc0ad810d1f163be47c08aa9053e22743ea858f1ef63df47c2845115450c06012801b02de05240e381c506023eb47c88f771eb20d1c1838fe71fca1f447ef4301838e071478483011ede0cf47c64f099eaa0cf47a849f1804a006c0b78149002605b41968123143a27c454e810b1ea204e47b195ab15790cb6009802503960714196832b0f160492782c16d07be4daa762ca711d6329643b28a7493cf296408589e69d473a5c578881115d53a5e40c881f16ad3a5617693ca9d271ebc3d5873d24713a1e1ab94629d0b0d5ca2d4e8189ba4b2273ece7d185e138c6134e7d89d6137c624476d8eda2f045e586d3179d397e72f905123e2056c8ba4e5f9cbe41140ac919e9cbf055c0aa908e9c8f241445846a18d420ada722c0c1129938ee5c684db171538d663084db189138ce0618a388183005c00680c09c43352c7a34e1982860d743d183ed269536be2ed938f0b1616f429f4d7b8fde174445d4d6f90b63dd2479d25b057a23ca6aec6652715351e3db87b50c79341e78e801127e933761bc86c0994317fc27f4b5b8bda530c21b893929792d561f48b4f9f8e0662589c3d910092bf69a2925a95eb17fc2ef8aef824e2032574d5ad24b529de2e981131b5d09de09c8f7884cb099413b83b494cf1a043aa863c86830d0419e927e94c347ac19f91d894ab35ec0eb4a4d900a16bc2da880d26d607d2522c45109da501c9e94a15a4aa12da49cc3dd2822523c40386e90c79049e34388070d8a049a01dc03b0d3e4f6c49c810f22751106037844093bb1b14344863c93a3164435887e29397373491c83a307424f64387873c937b14342f88552936317f48e849a38bea54dc307499d8d8e02542464015802a341a4bfc0152ae925e600a8e9692bb00544ae496f802a53424a5c01529651dde00a877681b3005406c483f802a20fa4a2c015207d223600a8a54909700544a541e7802a079a0fac01503e91a8600a86a0836f00540db4849802a525a21ac01508691f2600a954a8ef70054aa9473d802a5512384c0152aad1ace00a95428c9b00549cc4647802a5072321c0150ef5129e00a84a6824f0054093463d802a1932014c015005104d61e6813483ff1cfc0ff443988a24f0c21c46359b5a32840538e388c4314442bf853c8c2f04340be4611a4c20ed22ddc3cb014e53122a3c3af074a0caa015c6bb0d0200ac35b44f38c4213ca25ac0150cd61a82056c015015a00da20ec0112889106e20d841d2236125c886441d8936127497d441ba642448424c930488332404473418b878e3db2061c96f0186086410e82052509030e20e82071f29009e35887ea8047114422e9098803b01ecac8959e802b030c4e58d5d0186272c013841b002a13ec2ee8945096a1bdc8044015804e18d400e80150832008c0c5873905ba49740f18a45010210347c7418b8186272c0c58d6f109514c610d8205043a41d2011c5310832030c4e5818b004e005401185bb0c32184c060861105ba151a308c6430c6a1c2450a935e8b77030c4e5818b004e005401186170c221cec0608547803a00dc9af45318186272c0c586130c32009c00e801500464d549af80c7074e00dc39a88068923485c913820f20b91076938820b2555106606189cb0362351c0c542cf8a1a04342488914828323ccace40c38186009e013841d15de00540118ae91aba050405f85308283177c4e883a7100d009e577841d0c8618d43818141004e25fc4bc85ff1395009e01382cf1aba26744e542cf883a190c31a870515de1cf420c89ca8283190c31a89b10e09009e013841d15de190c31a85470282110c2dd870482830b3c4e5897f15de107401381410a8e0f4c1fa8fcd0b3614144d14547a0122234298c5ff0c32190c31a870308364d7c25d800514c22d5453b86d7162505063238027083a2bbc0a085312892498431e8547139518f657785310bca547c32188490b772bbc20cc61d1379))) (q (ReplayFast.packedGroup 6 0x1f0a17fc3c105fd07be0df81ee90ff0fac43f418982da06223a8c1cb0ea103c61eb80f09e3b05bc7b543b187623cc2784c3b929253c161b48fc89df30f2c8624ec587f63ffa18bc16d062d3ac63018d4710193a5e5d9881b176138ce3018d7787a60fd45774a7587ba29d267bcad915e218dc0e38649038a16442398aeb0f2a1d8c4ca4a819502034456a4a4399ee004c00d82b9148602046584cf7838e004c00d81c51486083410c822501024162562c3f9076929865628a61156932c60e381c5040b1244102821b20dd2d5e1f4940b0d852cc63ad8e84961f208440e89c7088a274a559c35705da511a53ac6f52b0d28360e481c507ba1bd41414a09a9860cf2502ceeb07be06ea4f6c40724c24daa4d2c1c7038a4364875820721ed1116311814a860f042c71041a587fa0c040d28587134a0c1c1c08444934b0c040d285870afe1e5c1fe8384834b26940d2881313a51e5e31b8013004a19240e2812519ed111631b8013004a19243cb8123269226fc22241a587fa28345028301034a26945ab8379156627b42fe83d5141229d2559c63700260094324879702462acc9a4810b137e4692504ca59066e28242018b0e947b0e84a9749a58296069419683a12a5e0c020d2c9a50602069414fc5fd003600944db81490aee15e42d8829f12e927b61f28aca935b547430f49a586021ec40d2c3fd14b21c4c1c081a5060217f452c833706aa28140098025147a188409289ed134a26b2310c5db0c4128f631b86490f2a0c9451e4b2d9662204c5964439898610e2222c445234927b60e581c52a090c061fe81b10602006c01289ed029e075a180c30113b131ee2868a76941b279c0d84a0985960af45a88713152d28165068a09141a31ec40b8a0498f70ff400d8025037606c430094a113da0fec0d34a09902628225a5c5f527d52d1e15e840093cf05bc4f34b4382863e1a59bc81d13992c1e2f49336955f0fa41f28a1c95530af42014aa387ce100a54ec5fd0afe187a538c103269129b609b86c094d31f641a24a61902e2b2a52cca5916ae20745a84a599026205c5a549fd87ae56d24f3c3fb26d5264674b8b4310262d1a222c44513222aa24d2c98508061c4cab4491f8802207c48f47fb8bda35da183c307153a0db455a4615902a2b921a0c615068229848f04341868e0d049384615a5620d048f5424b87ea092a237c4f90965092e00981c90036072c010824b07a63c141da800b006e1b449ee80c6849b11bc2a1424b8496072400d81cb08120932125c9fd134a092c3fd8a6d14ea0f3430a8a7102962054534461594ea0f3431b86490f763ac43cb86148ff71fec1e68a750c6e19244f3879714e23b1430a49e78d6202123fdc1c7038a38ca30ac3cd14b20f444088a690c2a279c1ba91a4849727f44d287fb038e07144c080c307a20f34368928f0496021423886b1096e2a8c5a886d7161d2a8e36c86d5160d0216009801b010909361da816d251e00da125c6370c9207143cb8aa3049a2cdc1258aaf21b52cde36881c5155e3fca126c1c504a209349138aaf8fee1f1c5ab4aa3954609441269234954743a4125910093fb1fec4d28409130a0f440098021130227f405f8aa2955707a48ed49fd838e0714128824d13f92a8e0e381c51546092c248820d21ad2a8e0e381c5153f43ac812820921b126960e481cb134a0ed24dfc9bf16ae2acc3b38b3094fb071c0e2957c937f26fc5548763155d1fee00587fb26d52656658899524fa08248444a478a623d7a520d21f04224992508c45724a51fee4dc8981081207140e380c30c8a18dc3fd87310e0527f682d8491042648524f1c49113bf41ec1049270937f1d943b58b2c9373004c00d8080934b004c00d802102da02fc01b49958436081483c4991821627f24bac6450c7e26944064615802600940d781228603205c4e6429f953e187a0d2c3e507ce29f20a5c1c9039618540a5840d0816101c14f414b9322052c0098615035e069400d830106aa1014204808112ea26545288a47137229024cac1c70392072c0e287bf07690c0601280130246006c040899513fa278c2228300932b004c00d808102162604180c1c7038a0dc42489193040a46320a5c025002618540d78123035a069400d8aa3029626444df89df146a28a42ec8301143a071c1ad813b132a2842180c40d08160c0450e49bf954606bc4ec89bf12ea1764ad883ed13310a7e14f83b49547163451ec5db0a2214fa30ac615136e18542c385fd034a18dc00d80250c924f1451e879d0c3e1ec40a487e3276615e251ec6150bfa4f142c381b1147a187c288816d0bfa191431f801b00424eb427b88b6953f18fc00d84fd275928f62c385fd003600940a4931c8c2b26444cf81a50c2a06ac4ec836d078a1fbc4df897b133205ac1f482d302720bb440b886710d24d1441289cd115a230c389834908020a244c54615834a27644ba8615036200940098123038e006c01085d9147a2b74a5081d7156a233c183813b132a290a51ec01b004a0d14a5081d713da28f440b8b36947b1e842ec854b10b222a440b842b158927b600d80210e26038a30ac1b1004a006c0108a9f029e075c07187130c2926e6176938c934b0fe438c4615902e2aaa29dc5db0b1a187a222c10d021e27b20d2c1a50c3a1644009801b010614ec31f8587088a16340128129038e) (q (ReplayFast.packedGroup 6 0x43c65b4491993a0434717446b8ca61dc2009c013139511160098aee886b004c6bb4427802638ca1ffc0131d610d0600989dc867b004c6a341278026049a196c01312710c7e0098b5a8603004c57a42c780263a4a14fc01312fd092e00988d4841b004c4a541f580263bb20f3c0130eed036600980d883ab004c41f41d3802625120e5c0131119072600981e6838f004c0fa41c5802621220d2c0130869057600987c882a7004c3bd414b80261cf2077c0130e1103a600986b2818f004c32640878026190a042c013094d017e009863c8053004c014405d80ba526a010d4cf1009006e0e78426802700840098b0f00362732012cfd1037100864cc899e803726e40e9801314ea092c4c081c7038a267c00d83771ebe12441c287e11302074c0e381c52ae1006e0e9824b1302267c16389848027074c44e8012802b083410c9058802700540108a431302004c00d83ff010232c2010c99f004a0e1402f814b034a004c0e4801b00420fe44b7405f8e261852012c0151302267c160898a802b00541c28015004a017c4c081d3038e006c0e287b1010e18540428f5f29ee16241bf83250fc5021e3d88587053d005600a80250c061ec44ba81d3038e26040e280c30026006c35880c7010e124200ac1d3038e26040e280c3004a017c4c886490c420052063c98106ee0d9455a4025804a0d5406380e914522cf458c8abd15ba0efc2fd83ed08024d1c9f540e9804a031c0a6805f06aa040c0748aaf01de0efc20088c3118e4d1442a959d143a04ec0b040ef9b3628d2074c98103a6071c0e28ad5143e2ad42fd83ed028647248ec820902b90216063805f1302074c0e3801b038a008435894f7088a1c4c07480ef098a021440c8a80810b2a5c0688b22804b18fc00d9395018e017c4c081d3038e0714061833d010a0c7c01286150d6207540e5402583a618fc31b81c70036009418086b70b22054ca788a6086032604358837703972b3c56a842f15b902160e981c713020714061805f0c7e18dc18081d3130212440e580850b224aa20e5c98103a612440e381c50186004c00d8d870c29031e02f898103a6071c0e281cb01860c7c06386150c961ac419641d583aa260219ec98103a6071c0e2922b24e6081c952432d9302074c009801b010e29f2063c1cb00be0c7c19e86010296004c01281ab13a60cb409283d50b1a0cdc063433d9302074c009801b010229841b28490863f074c0e38981038a030c31f86370603264479480158026009400a81288397017c009802513ce0c7c9e7405f8036009402f81cb06020e84a4e4301803600944f38148818f26040e980130042031c19e89a4839726040e9863f0c6e071c0e28991070a030c0e586491e5226fc4d99234839726040e981c7038a030c324833080bf26040e981c7038a017c4dc8f5e80bf074c0e381c500be072c18087db0faa0cc41a0814b156a1e545654301839626040e9863f0c6e07144c886b90c923ca4239833119ee1e7c24841cb9302074c31f8637039607144e387e113221ae4794858519ee0e1c18083d70665017e4c081d3038e07148cb922f24ee4794104820721064aa404289c7089211ac9628543256e4af42918ad900be2cb43eb92c6938f1f74324479590322b02324c63f0c6e19243ca49b39302074c0e3927d040e4aba3cac9911e521e524ccc1d3113b07240e2824b079e09f4368800b11391cfe1ec879a83ab0d7c0ea881915951c0e0f48137225d111650f8a35103228b20d2c445034919161dc8b568c23029c6ac8520867b296c4fa80a715a1074e0e98713067a27643088815139918460e9833d0c8a18dc0e38013003607144e38611081a102c44e82d701021c0c7b4800514a228e436a8a4a8c23074c1fc833d0026072400d80210e7e052c4b7861092f752840eb41d383a6191431f87188c2b271c4bd88190c2925ee578882116a11cfe52c8ae515e2203c5754611834a267a0e9c33d03a6184439f89d88c230ae419e81d31302274c4ec898b155e0efc1bb840111864d1430841d383a60b744cf46118c2225ea3cbc5db13d1005631b8013003619240108795002a1e5a0e9c33d13b226144c587ef0792277c4cf8819138e274c4bd89b3133205ac06881d324b5277e4c58985045e0ae420589e712f624c44d9432d865a052a4e9c1ab03491cfe40c89c68c23496c4d9433d9302282430885df067a071c009801b038a274c403873f01023e3a4e9c981141227b4308844513a518464c08a0913da1844ab681b905ce0fdc9b54611941226040e481cb13be101c30849df941255b49b589df0371282620583dd1ff60b7a4efc3f705be283437a8a08867b51f419e840d1df60dfa19ec40d067a11140dd433d881a274c19e871305bd0cf619e8a0c93a7274c59b899e93233a8c4c88ae08923071c0e284911962277a7acc04b0a853d4ea7c923a901317a44044f518d8a1d127a1c08f205d3d062ea84830b593cc630081b09e57199433188009e5317fc2ed86b90d6a27a62c589e8897b0044006814e80bf017ca4184bc93971e0c4e54f21a34205548484f1d93ce3c72658c2b9196111be2f1846e96870fb45a146178ba6185a2ddc5d70b7536ee0898dba9e2705bc789493d88ae24f215fc2bf0c512a762ed8a9c94cf072c53349b18e6252924cec57f13611f0e1e78f5a895b12b44ce446588ca) (ReplayFast.packedGroup 6 0x271c27d8a9d1376260477583df07b227bc087833b13e526064c088e693bb207447349d382ea264a4e5c537135d26962ff8713150a187c26b8848931724e45938871134925d69ef855291cf239c4ba89d50b1a25ba4bac8e71396161c4ea48e791ce25d429b8601066e26ba4bac8e70a6e26bc4be83370bfa271a473c9cf0946269c4ea89b509c2266c473897d082e104c20a83fb136e0ad44e087a10bee04ec265890f0ab5239e25189a7136a138420984150bf64fac4c5886a8a6f239c4e789d312ea27744b78a9d07f617fc38994b7035605bc24785db0a22170c92f800f003e026c29f85db0e6e1cec399812329b614dc9a180c3007e27940538a3a93bb1c4c25189dc93a71c4c25189d313b9277e387943e93bb269c4ec897d136a263426c884893a7274c4ba84a3068a06ac3d092591382105c2098415137626d44bb85cf0bee05a42a88ffd28b1274e2ff89750946176c30f84d713a60d140d592591382105c2098415136a25dc2fb81690bae132c7fe914693a725d42ff85db0c3e135c38989d913a628ac58d88491519274e49c897c939b26d4424898c93671a349c1496f835625ba4bac9b312ea16344b749a5927228024bac9cd12ea26949aa871313a527661f383e9142d274e4ea898d130e27461bc83e7155127364d98976934b26942c689b312dd23ee32588fa899b13344f049b3936606ac4e5c97d138f24e44e049bf967e24e451b49b991de23f24d9c57f12de25d42bf8587091e12b44d2c9d51303204c4ed44ad8bc205b42fe843729861b84387814b01d21d3c256848d11b61fea4bac8e7139d25be4c0897691cf25d44b7881711ce20745ac8acd07d226ca473c9a529861b4421b875b103a0f7c4b7897507d2104420b84150fbe26e4a9c89bf0b9e127c8e588e6937f2a2c4248b1493730f7c3ef8b2110922a524d2c97513270644a7a497592ea25bc40e881713b627542ef8d991336264c1f289a493672c9420984150bf6212454c83f92a5e2cfc26593a70d8526962eb8411082a152c4cf885f0e4a21d24cfc3bd06da111c2a5484981a221224c5c835099525be25184e709ba2be24a2c3ad074e0c023efc3f9060113364388a26894713343ef8945099a13dc26b896f135e128c40b89da894710442ef89f10356261c4bb80a70dae175c25188ed10c656224bfc7a112a704ec78444cd899a254c4bf898b161628dc0d58a0e93333bac518498b92fe254c4b783fd099a05d44cc8a370bbe262a4ccc97f12a618044ed89918bbe187a4c5cf310c3d25fe4b7858b130225fa4c2c76714ed21c6208841710e126062088417137621c62e9887092ff13344bac97512f9254e266897d12a625d60d5897692a713344be860112de25d44dd858b12a525d62ec8411082e21c608688711ee925be4d081ad1289252e325890b0aa52516266897c91ab17642088417021a21c41a74795835a06bc4f0452d810a2682266c52d0f2a104c20a8b0b09ae13dc4d789b50bf613344c683f906020f7c1ee84cb12ee261caad88f0911b0f7c1804849882610542fd93a903351f7e27e89ce8a5b14b427e84f709ae276c4248aff161217ec40b87df15a5212629684fd09ee135c4ed88490bf626d2424c849111914b64ed87950a5a23542ed8f9891ab1fbc0b58417082a251446a8b27140217441a78859122a17ec58d48d58fde23544ff85d9122d23562fc816b082e10546bd88d4928b17847cc489d80d2539a296c7950bfa187c2f085c50b622a744ed852d113a17ec4fd8b1516422ae40868369026e388244ec7ef02d6105c20a89150b5a216443793eb13e60d3c55d452d8bfa276c3f787950822105c6be952f0f620f8c2bb812f128a17ec56b89fb162a3dd4086885d1202205c296889d163d25160b58417082a16b44378198927317e4ace886926fa14ba48bc16b082e10542fc88bb11ab242c297489d8eb62742446c7ef02d6104420b84150baa2454471849f0da62b9c3efc1af0fbd212640b89ce907f177450c47df8fbe17642ea89f88fbf1fbc0b58417082a245c41a89b50826105426547c9882e104c0a18553122621bc361479f8f460fb40a182d48f2b162c2c285910822105c3cf88290f2a17e4297891310de56743e487df010a20fc4fb85d3021a149a41fc5f90a5e244c43783df06020f8c16947df8f9216442c2858b0f3e20a43ca85f90a5e244c437959d010a2b6a3e4c5910b0a162c3cf88290f2a17e4297891310de56743e487df16662b6c2ec81af13fd1f7e0b58417082a35ec2e98af3035e283a3e4c5f90a5e244c437816b0c960e5c16947958822105c5938b3b0f2a2cfc3b185d10a491e563ca85cf0ba62c0c50083df035e2b7c775881d16711e7e2c2879f0bf617e458d479f9216219c29793eb157d1e5620884170a4a149c3ad810d086e2802297c417082604e42a944cd8bf60344209841509ae133447a886f24b514ae295859f0a5d1dee0c2944302511dde6558a408ee3310426d8c4c8e7b30844088c228e13307463286b39026318a329c049005119362a58f251d29192e20a841711751926373805e8c871ac427c847e8c7f177c3ef87d9100a0e8415a463d86b60d8471342b38bca109a048c2b30122359a31bc6f71a9911161fa83d30bd2111230ac6152122082491e4615840e084c83244c5a43e087c94144a7809612e2248c4910216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc05c80288f2b0feca978b1a8c97496c54144a18822105c2e38526858f047c2a2400792320b1c25080070c961e9c5a48b35094217b42138ae3168a1e5440e8b408f2b12842f6842715c60f7c20884171dd63bc443a87130f2a29ac21b8b2915220eec3ad8ac3057a14941b189071192247a3d3c919000e192c3d3898d16b217b41ef842715da268459785c71fa228cc2fa882112ee2c343d28b209343268448c498d8f4e2464003864b131a276c4d0c5e7084e21d4297498d9232001c32589db0f4e207c00389190822105c2f68437084e3f443ad852f15b6288438985c70a4a2a0c47e934524b62b5a43ad4c3086e1b8438780868f4f0b1c4e0464b91f61e9c2fa87ef0b9605ac325886710224fac56447a791f61e9c4088aed035228ca003c919058e12840038875130e263459a8d7d15c526364e085cb0fde105c20984150f6235f440a8ae70e260d1456b8a83144217cc068816b228e13524c3cb3f1afa2bca43ac7a7167e256443a8b5292b31ec42508b49082610543898345164a2a644ec8a370be6034426a93a7033521d6250882116911e9e250881913911e9626d83948c572c7c20984150c4f17cc26541458a2e051408a9452800f0f7c31384a10f4a001c59a8b031dd618aa3d2c3df1b9a189c2508959130e1e942e38795166a240c57147a587be37344ac84370eb6128420884170a4a23f447787a51afa1e9c57185f312511e9621b875b082e10441ef8dcd12b2149441489251fa2128459a88750f49261e313800716723704581400787be10dca6185ed000d25665808b2715b6240e301844490eb138c4e087a79afa2b5a3d2c9d71455189e1ef85ed0942104420b8415091e2604a6184371b9a1b443ad8795000e2cd45938627167118ae4108b388c4f149427488751205001e3ba86690f7618ac20880070c4e104c3d8952f07f20d040db8a8925f24bc494592f30f4e3bcc4ac92cb20c60cfc10a87a493031c3c0a94919858e12845018a0113f624644fb88191042207c5078a0714161c4c3d8952f13d60d141d089e11dd627e446ac4db11a924662508a0313f617cc1638a010822105c20984150c0624646be83f514162034408881b0f6e1ed45078a0702960f4c222839b100627e44ff875b09b614944dc84ca9253104c20a84e3099524662508a030b8a172c21a8a0e8f2b12843ca8b290b9e2c123cac5c70b922c02297c9191042207c5a643958826105449484ca858f0b1c09d89f30a5e23ec163879502720e524bbceeb169925d64848dd329b925be25081b88f2b04e44ba42c791f614bc3ca82c712de25d60d4897c92df14bc47d8795058e0e561ca83df1342207c7e88a271b9a28ca1cac9db10322682163c79513fe0e544fb8819141e2784410881f068a281c1638a0a872b27844b78607072a282c1cd8811141d0e6e2f28434872b181c20984170be2154c48988b3289213fc50789f30f421fbc2dd839507360d341b289e492df17242e5896e9297181c22247958826105c2f88553122621bc0b5893903320e5c4a585c90b961e544ff89f712df27e4507958d2892281c40d8a0a8f2b26ec3ca8af315a60f7c6e68eeb12332bb440d8ae6921f138c56b479587a226bc4ed8eeb2892273c40d89d48aa3128451784db144914be29789770aa21e544be88fb103206a44d048fb894227223caca3709422d2420b8413068a1e84a6e8913116606a4579882116a61c4c54c8acd14a604ec1b085d383d2068a2a8c5510b8e17c42088417086e3f443ad8525105224943078a2509c6136c5188dc1144515462508fd1145d14be2508417082a05ac2fc81390a5e244c9be886f03320e5c48c85c7139110662088417082a106229bcb252b1a2bfa250c537134206bc250452d882e104c20a85f70996243c2a844a199421e8404284a1035a14b45158795146e05a42ec87ef0b7617dc51245bb882e104c47d452d810a276c25089c119421e842fc87ef02d6105c20984150272156c48588bb0bb225da251c7630b7512864b784a10bae128c2bf85370822105c4dd810d0a4e241c431834f0a5a276a250c96f094615fc2088417135e26ec2e9810d0a4e241c431834f0316276c14889868833173c25084190a4d25be4bb81af0a6e268246ac3ef1091128e29b89a111aa06b44b784a312ea269c26c89b492eb273c389897d13360fb44e648d592ea06b451181af13f202146be8b11161a2adc46a880f07da2c0458485db134a2bfa4bac5fd0bba06bc2518975194214444e584110d1a4eb400c800d0a7e3fbc29e81230b861e4c3a6848900bd25d62fe81af094626044e5897527ae26324bac5fd035e272c0d684110aee01cc9ce89749397104420992f0931b10442bb85750d1a4eb400c800d024a25d64ba91ac9303104420992f10ad232824bac977021a26ea4b7c5370a5a276c6be880f13a9252e20b84131295239e4ba81988a6f14dc4ee89ce8a6f239c29b8659135d239e4b78981035626d44738417082615fc4bb89c1077a0de42fb83450e261e844c6855107ce244c464840110260af44ed9355130d25be4b789819302239c29b84171446272c4098a371dd62c1c1ef83d90eb61c344f08a1b0e1e021c53b8a2693972604473881d1461260647389cb1302274c4fd8813164a530c379881d163d271e0ba81b09303272c47385fb13a6260440e89ce9303) (ReplayFast.packedGroup 6 0x30e42b2925b0c4f1c4c5ef456589b617244324417882a317c6228fd11722530c21b86690eea159462d82bf03aa2f7a20acc590b96206440888151836317462d83f50aca2dcc20a8bc7079e0b7420b8bad0366103c3fb8c090e260d141aa837d0fa61f5c6158bdf17ea07a4176927d253e08749cd441598b2206460d881118ba205462d856516e60f2c0b485cb0fde105461c86270e2607246048bdf0dde0fac117862b0c972fd417688b510b2152a315c71317be52dc60481c906fa1e245d683652041189e62c88191836205462d8565036516ee5c88c450a6e2eb22b2cc4503522e445d6871317be03940688c09029a52dc3814551a8664faa29bc22f057624c2297c3dd0c4650c46e68bf50eb6313c1b693f0829f163419b40fb81f601c40a7452586fa3a6226acf4d10961336343893310e60a8c7fb449f893e230a250d3eb1811127e9a2925b188910668168c4e822f045c9cb430f87a60f0ca24951f100a313c3688bad0eb6044c81681cf10be217444588a3061e095220bc2dd079e3e4c1aa817506fa06cc5d68713296e30245fa834503922f7c17687d70de207a49cd927b043a4a7220ac6d90aca3112209c8170e26316a208c68d0eb1049e09383410ae5059e3018166872b180c28885e51002201c3c6816787420e9caa783fe810f1e2c7f040078b7623ec40d8167010e105c20983f508220d143d08687072a10641ff805f0e9a2c6ca6e890b10b6273c20a87f5010e001c6dc8a650a4214da20cc70d163d0e5600388fb0b9a17cc1ca8415010e252c47d84db135d1046208808711f6206c20a83d3000e17344cc8a23144a154420c4411810e0fd447d881b02ce127c1ff870d0e2a2c7c2088a92893f23ec2fa881b082a021c00385cd093e2ce4ac68b030f4a2c6a24fc8fb000e173448b8397027223ec2fa84170826239a20ac64b11f5104647d85f30826105426a41678a5e059c37088fb0be6001c2e6839482cf059c29786310c5e021c00388fb0b9a0f4c0e8820d0eb603a42088b15083317cc1ca441191f6001c2e68411082e104c20a852511fa23bc2668627154d059e318862f010e059c3ca83d3041a127c59784192b6e03a42668ab0883318c43ca862f010e0f4c1068167093e2cbc29780070df61be45398b0d014e043420c449f8f2a021c297800711f617342088415103612843e495b70da2127c47188ef0c551f2631887950c5e021c1e9820d11f6206c59580e9099a2ab23cac8fb0f2a204440d8b528f2b059c47d8b59102a2d32297c52f13691b86592816711f62044590452f91f6138c26d84a10a5e192e2dd881113b516ee0b389d48b5b1ab43a2452f8c6218bc0438007082e0f4cac681d1041a1d6c0748b0114ee2a92250c08702ce23ec5a68b0910222d4c1e985e90df2201a0e8c6ed2b6d021e0e8816711f614bc5768ad710222bcc003870f0e1a12842f28087073a36dc58386d114ba159456944a182ce23ec29781d115da2b5c4088af315b623ec2f980070b9a13341ca8aa109b60f647758ad2873b1794043880083a323ec0b3881f13a9059e1ce816703a235f4a9785bb07c60fe43708a8310922b5a0e8c39d02ce23ec40a84a111f6074427484e3164a512457f8b150bd213346cc8aa683a307442d6800711f61734307892311de24a43258ab8894325bc0e8c5ad068a1e842508adf03a21b8648788fa89430d143d085ad09421b844ed41d1800e23ec2e6841708260744a6e46e1800e23ec2e684170826252ca6e937d124e183c27489ae8943001c47d85cd130e252ca248b03164e13a4086860f108612822d6c5ad11f516ee6be89b71441059e1ce88fb02ce16b62f885f50be61e545108d7d1455059e0b3899b073a16ec2d687c9072e1fbc1ce85491afa261c00986e115b51f261ce899b02ce16ec2d687ef13821f245108a37289214b451384cd1435192e58d87c9144916b600388fb0b9a05a420b84150b5a21bc4388d7d2a5e288456b83f90c9521c6003816911f6173420a84170b5a21bc4e086c312f916ee4db83450f5e1d6443889c1000e05a447d85cd068a1e842dd48718822104c7f54759a72a4f5c03781d682cf266c1ce800711f617340b48417082610545738d7d167217c43ac87a10276059c2ad8b531216512442d88bb16560e3c7b6475991f60e745738d7d167217c44cd83450f9228c226ad25b01a213521cec8fb10420e741f28ac707ca0f9c3898a7e873b23ec410881907391b86a9783f9074226dc2968eeb099a23ec5538a1b14f62a9426d88488a5b366415183d90f0a16c437686e1149a071c1d487590e1e052a266c8fb000e40b4089885d120212821cec87111aa1334296839d06c22b321cec00711f617340b48417082614b459f85f1137e0d143d08acd29ba16ec09d8913073a22cc1a6452d91f6001c20b841300264fbc59c8aad12725534518897510b1133643888fb000e05d45998b2b164e262c266834503921e8458a924f0a5a136c58048d591f654bc4db83a107f225646e68b2b144e2a2c7758b1511aa2c024acc95916a5269e3d987ad00bd21c64388006934b18e449949a18a2a25c24c6c2ed06ba52aa0b3c0070bb21fbc0b48417082610540b34977813e040c3fd44d5a74e13520aec60502ba069a48fc239046e22da48cd4c30d120c7e1ef80d902a61b1418f47a787fe0fe434487188173)) (q (ReplayFast.packedGroup 6 0x1c0f747c9800e20ba316c0070c591e96003882c8e23001c415462b89fa18aa31bc2db079e1bdc11a86370e8a09f438886670d710a2616e82888f2b17ec370478d8b223e9a3b7c3eb06b60bb498647598ba21daca1346378ee60b6c1e786f7046a18dc8b487448e830b747c9470389fa2bea370c3ed026e192e08695b28c87177427b862b8b223e62313c4750d1a22622ddc58f0c8514be09783eb1d29149605e8ef489430bb4a77441985ae149220bc91d0f7110561b294fe88270b746ba434b8bf63b62187c13713450a2637b93e6829f1d04a614113829e31742098c5b0e262f7c18782b9082e306c40983e7082a317c5e383bb02260d2c5b94113882e306c20a8bc70776053c62e881318be044c2098c5b0e262f7c1f3830f057217fc14483a107b220345fa86510e1e1c341b7839d08024d6462744178226104c62d871317be0c3c15c82dd188a2f1c31484168827053c62e8113101e207462f808518350c3e089830f178e105460d81af08262dca20ac14f18ba044c409881d18be4d5462d4413850e053c62e81130bfe3284042868718be06b44078b9118b63114072925b01a2219c42d834f189e1e5c47f8bad296e022435c812a861f053c62e8113061e2dcc0d78c1b10260f9c1dd82bd18be0d2e7e88b9118120d8c1a5430f829e31741e3830f1836204c40e83e7057a317c62d828907b22fd4387870d06de100c2008c39118a1bcc42d839d08310a26089814f18ba204c62f85df103a316c775880718721b44308414f8226302420a8c1b07ca053c2098bdf05120ae4250852f18be0efc5d68c4506be1004461934524b6430a250c2890826105416f4289829e044c861841317be12845e38415183614bc62f8c450fde30241448bf506ae0bb41dc83e502d6496c9a288c3080204dc2b2c86710d22094456943a8a5f104c5ef8113029e17844f88db705222e4462d8c39188a13362fd85648827053c20a8c1b0226104c1fc888d18bd128620a8c1b022630241448bf506ae0bb41dc814f07ca0af420088c5111222842508c5f0fde50b40b590c289430ee421b94c30eb61b4418689772a550a260a7841518363bec62f841317be0a241608bac8513053c0898c09082a306c77d8c5f03562e4409b814d08262f7c5d694b72991053e20a8c1b029e13345ef828909422fd2266c11308260fe462f849f87ba0c021a5c49f08010a2620a8c1b022630241ab82ed029e2dcc1de816907ca14bc0858c5f1e8e1fbc2ec8859133e22a445a8289069606c2250c14f082a306c089862318be205c62d84a103921332250c6ab0de2565a0a7c41518362dcc1de811318120f942ff8bc709420ae42dd8bf506ae100c2008c39118a216c8168c4f029e316c172881707f21c5462f880d249e071a2ddcbc70942105460d81130c46317c20982de899b10540d844a196e6044c604841518360f942ff84a117ea0d5c2668bdf08260fe4389871518be203462d81c70596493c2018c38899b105460d811318120d5c17683bd02d20f9415e822f0802230c46288b510b61fbc2d18fc3205a44fc62f863f189e040c3b744a196e610540d884151836044c3118c5f08262f7c15e881718b630241f283fb0392258c38786ab06c2100c61c84fb01de1d1220ac113099a044c0428c5f19421e841fa8c090bb210545ef84a1178e0b5c0d68d7517222fd409b83ed0c99128620a8bdf188a044c3898c5b010a317c2ec8c090daa16ec1508bad035a022c5c885fb0942373c5fa44a1822630241f68ca10f420fd41e683b509420bac4348365026e1af22ddc113010a317c2ec83f5181235d45fa8dcf175910566048287175a52dc0f48365082a10340898ca1181206b45c88335026e476a20ac627175a18ac62d82c3022630240f483f5079e0a1ca5b83eb194235d42dd84151f56462c11693708c570fd4089862718120fac0428c5f0bb232843d082dd035a35d45c88f1117e9189e1878bc68b77044c0428c5f079617640b487ef07ea30246ba864a861f0c3c2dd44cd835e2dca20bc1ad17211056081810b021a2fd4627837d0f164bb4207430f835a044e62c841518be105c5b98113061e306c40f882118ba316c009852d1b72313c5fa8b3118110c3e20a8c5f02260a4461c8c59082e0bcc5b983f5061e317440d8c5b1b1636e462285af0be6136c40686870e1a03a4313430f87ea105462f8113082e523c5d69261061e2f7c11a81b3280a0d143aa81d4861f316420a8c5f0226523c62285f3052230e420b830f18b613a41798b73050e15945c88345099a189e4d48bf48acb034492d93a71d010c3e0e481b28227105c5b9841518be31645e383c70226306c40f882118ba316c009852d189e2fd4604902d07ca0d5c42d88c508020af4313411398b2105c1798b73082a317c0898c5d1036316cac68c39188a148426d85f32b79044e20a8c5f082e2dcc62c811318b631145d68c81059230e42f48d99061e2fd2089c41518be0f4c6e68c4f082e2dcc1e3958d0a5a30e45fa8c09175a148408982ed039e0d6480e4417882a317c62c8fd10bda2e442fa8417178e3bc41488c5b1872206c2e484e918ba0cb4622871713122f7a20bc41518be3f445c88c59082e306c1f4881f10420eec62e8c5b1df62fd460483570e2631144798bde882f316420a8c5f1fa22e442fa8c45082e317440d8c5b2b1a) (q (ReplayFast.packedGroup 6 0x4f4ad441dd8abe03444088c4c830f2724a12401d8a4a182400e81870a22180c0d981891081061e50381870eee0b741e783831f25007650381871472149400e86e5121a2a0200ec3191aa2032c503818705ba0f3c1f9840f14720df4044801111ae0d54302852503520bcc0b78d910a2220343728a8114fa211c53d87930bc63f5c13f822d0a8a077404f81030a1200744fa817d10b22174447885514860a641f58a59981e20446084a4397ca20445f34299853a0a6410781648633281c0c38a390c1206a416e83cf07e6103c1be86e515020c6478385010e8928e650381871afa0b741e7935091af546c51c46159e3629622afcbe501a2312a292c187140e180c54086f107ea203416e83cf1f2635f430494b707063d340ed827f0c2a06cc292818914ba157c00f85088c2b281c0c382dd0c062a0437883cf1f2635f41c181db04fe3d34a5b83f5101a18240d485090c2a166c2b386ad03ae1d146a88f3a8c2b007cab786ad0111142675f8bb285672e5c4088b9883b3312c6218c0516de26345f84187940e2a141598a850522182428281d90eee235c771951b26ca061c2cd8071138107663048a87140e1ddc0ec8a6e880f29d403d41d98eee18245438a07080e1034542829103b214144f4807b1d2e1424528861508e6290a542c77712f9097e12f81db285128e67a58a38950755eca24956294e729cc38c41bd925a02f40de4021a98617b40104a818e1a29da423c687079e4d440ed87b514410c661e7860507e6069c0089351028e191c05d884683bb178c255827f0a7252442a241d9879e09b412f83192a3e200c1da81dd03b23f1218cc26d04be0c648eb40218042235253fc5f3259129f60d483f30c0a05bc1e7880d0f6a1edc5379351038a1c34a1281db14ed29d6ad28a7486330c644014a7b879e0c4c2074a5d879e0fd47c9870d07fe297433386650706492c0c28f0694df0f3c1fa840f14de0e0c11c8f4494ef0fd41ff4a75a4ea082c95f4a73847231fa535c1852495142630485090db629aa537c8732a5929ae35d8a50827b1b4409e4a658b92171c7644a618b9a21da52ec66322a1296e2d7947694b353a4277833094733c3c0ae453f86d20dd46aa40838a2214fc51c80828a7f010c29f4a3980ca01a498e47779afa281a00fc777245e49dc10592c08023007c00893e102b90a068b48280934f1fac4d387ec8c2b01ec30a908f04124a0230ac21f1b25131651c86150989294e3d9808f0d6d294603d8a4b94960884103929294974b7c105928086330c641da4a43a5ba081c94840938c5e024a520d3fd0af11fa6a6a94670fd120c60b8883094774efc5374a398c2a41ca4d3c66d134d28d61e7823505ae1f0c0dec27b037a286e140866b04f5283e2e585c91c0d281e50d8a0f0e7a1bd46dc8ef1072a1d6c5038a3518422da45ff8c19146f26345f54a35903e31546078b791d0a2fea39ec73d1467207c40c8c6a9463180c38989b70f6228c440c8c1517aa305c5c384db049128c6620877117ce31341248b98945f345c4088d18945b1c3c02f4a2b91921002514cdfd102237ea513ce27102238a2512c2ed0216505a511c70f14431c3402f49f983ce27e250dca1b143f287c60f881b1841287e40f882118cd286e50b82911436307c60a89b72a622e1c5ea8a1d899a305a50dc291104230f430189b72a621ec45ca8be3189227a4124c48301a2092250bca171433307c40a8c22942f208440c8c689417282c40f882110323b9a507c609141b26dc0dc4a0b9416206c40a8e9e94173a6c4088e9c94130f549ad46fb8df6212a503cdb90e1a1c3c0744a038f121aac3f64a0187ca0f9c5e949fb93f607a4a99490d83b61ab448649ff83b624324fdcc0109ca300a4fcc5830f621f8c35887d093ef0f941f38dec853f17a414f49f596d6137c5b749f397da137c5f847d18b06144430187b10fa24d5c2b949ef8b0640144dac5830f6626d24ead40913aa31524f6d46712dd191e32380b5005127ae0358b7102162fca4f4c9e909c6136c61e49e9989213a461a49e18bea17cc5c6496f846a2b121b5c36b12de2e7a1b5c36b06be2fa24eec37929b118f64f0863d13ba39524f0c63d13c1279e40c8ece93cb17d469249e186f20db470d49dd86ea3852372c3fb0dca1bc41ff49db85f218ec9e849d9986e136c62149d78b6247524eacc6b0ed62fea4e7c813173118f61b4863c8dd71bf4375805e8c8f191c01449cd811201da4e5c48b018d272625c847a938301dc7cd8478937f1d8c29443258fc60c943f54455a5fa24f422a92ee93771aa4357805e93730dfc3f349b58a22079c7ed46478c8e027245bc01f0a2e22da05bc0b1016d26be11a82d904f5266e2e385c91a4d26665bb881b16f1262e1b394ee930f07a41a4497d92fa31ac40d8c6892fb20544088c6692ef2e5c40d8b9492eb25d46a0881b1a7d25d640a88111a7925be1ab8ba092b30064006812892731e842a84931821e2aca494c3dd1b9903ee07d82b6924f052c9264917a91e071a05bc0b70051243ea4788f3068923f621b87750f02075247dd48f28220752479c7ab03a9045e289811691cf043c0b040fd8ea603f428d48d58df61ba402f48719e86071a424c0c1283d195e32b94229087105c1d782468c5b1e94316482f83d20a5a416c25f04d20ed2415c0891f1d07be02581e4800f) (ReplayFast.packedGroup 6 0x324a01dc603036a35f429785c90b42109c1cd85ed0076007450785670c1a14a4706881b1c1d183664b881b1931159e2748be2807716840da84270bda16d4301839b07a60fd440687b70a5e182438d870d150224c40e8801d018a00243368665141e06cca5b801129aa0ed443d81d70ae2159c88a90cf21c643c488f910d0cfa1134105803a8b4306d46be8a430a5f06d429785a10b8a16742e485cb0c1a109c52981a91a5e2ba4761452f836a14bc30183f5101a1edc6be8c3f1806206c4088c3d18821c34498839b03ea2fbc61b898d16d914be29781b48a53043453086170b4e169442f885d11d22404294452f8c060fd440687b70f4235f400e8a7d084e0e6c2f68a8d0a5e26644f480a7084a1484629885f10ba21dc08688e91202169c2d28529894a25b4294452f9afa180c1cd84270bda007449881d90be6136c490860f1246249447788a910b6281cab5852101962d9c5b2852f03ad2a3600e8bcd17762f145b0881b131a2f2c4988bb894fb29ec5428921056606a453f84db14f92a166268811189529fe5bd881116f129f6053852110be216c47489250c1e169c2f984a50a4a313253dcbcd10222f3a51ec13706d22d3a4b6c6d1147922d645a8ed110363b3a45ac81510223b32445c521014e096212dc3c90db21fbc29080a710b2217c4b688b51116096a490c5f5124129be1b285d294cb17b42134a538b8a109c65e4a3d8eb656da518c54b1b5123de37888f68d9f1b3c2464a25992214846cf4a2396ee14845e546fb8df62d8a508cb6f0a422f0a507d00716c51b3e36783b493cf20844f341bd87b606f2505c7ef1e81281e26d8a7e93f3294c35d499b8786289229fc37b0a7d2116505884492e3007408947d18f9e35723c8c2d71d3100ee32a803a899319fc26446dd86ae1b72305c655142116262fc8dc483eb0f7c0fa44e5903e208476641b589ca06d42c486db1336182c40f88190f22137c7608ec3136e1f442968d251d7a39840e18e368f233a9475389b70fa214b468d8ea11cb2070c71544e5836a162436d899b09ca136c305881f10323ab475789b70fa214b468e8e5b1d52070c71645898f22266c2c4881f103220847678a311da116263c889f9133606d4305881f104225c42c48ec092e31e444b8801d2af22f643148bc092e327e471d81b492631c344b84791933606d426d8a07036a13a426d89f913361e4430585898b121ec4a9783a11b9a24c46998e6b1da60d8409b8b55021a043c6608efb1c7d1e460da84db13f2266c305881f267234d47058e6d06c204dc18e8b5510ce040c42d88890f22330c77894c30ff6375c3688c7c8f230ef4360810b0a421e4476a497187b2262407485b110061bb40a5833d12e127e64db89f91336207c61f4a07903231324fcc9b7036a136c4cd881f18951e466eb87911c8126a608595b293370c640da498987b203a4402490d921a3a2426d8e8e921b138c2748e82836b24340da89891032266c5078cf107d20c3c6fa499b931220840da890d133654bc1d083e31b9a55fc4d48a6f0e1e054c2fa89a30c1e04dc4928c911ade37ba4d4cced0e1e14b4675815319ca17cc4d48c6e9337262440f81b5121a33bc7028df307d217241874989836a24346fb8ce90b92379c1f6830e863f28f46e641b5921a0c7c0da83e7104220643018b9913121ec44cd870f0e1a27e4765830f1cce0924737499b8f62180c76782491db9262640c881f1da239dc76f85f513364faa0dac821103e06d44c4952f07423734503870f02a632ec2fa83e71346183c09b8923124a4d1442d925b194e3dd47344a07aa5e0e846e683e714de17242e38ec6931306d44c485110bca0e549f78a070e1a1bb40b38a230c760832503c5f50c063b3473a8e4b0aa21e841248eda931306d41f38a651311266e068886b106a29fa4c4c5f51346183c09b892315fa39b20dac1b5131124c635887e30f0229f20dad52f074237344cd8609036a54bc1d08dcd1a1234dc4988925151a183a498c85b11423dd463a84371df61d6c4988cf8931334f469685c92682342c1b0860f131234e443a93ef18ee26a467d498987ce2494497885b11923dd463b8ef119c20eec5a3431f940e0c7ca81890d170e17d44c4952f07c629ea517c70f0e1a27e2503c31f2a06243451783ef061e395c4088e54863f0c7c1f78a072a5e0e846e69581150a0c3c7274a858f62180c1f7824914f7268c09b8e50940f0c7c1f78a070eee393c09b8a851345281e18f890d140d29be1878c0c940f17241f785f51346183c09b8923268a29ea18fc90d1a2229bc9e6843729861e043ba831f1446281c31c4a6f99fe0fac2e48d1710360da468a93cd086e530c778866919b2288c1178a6f0efa183c67983810e66248c17683c11fb23f7445a4a8d8be634ca0dac70f02a606d2545c23704721232542c5cd2b0221d46564a7d8eea288a53dccff24b63942537c5f30bea344a52ec81f1042384243bc5c910ed235e46b8dfa921b24344db873c94733f440dd49f586c2100a4e4c8151d1124367e8914290ef029c43b48d7903637e2423c69728f11dde744881b1d15009601281ba8df714845db4525986a1b645e14319982a136c60b42998ef21e2402f401d803a1c4c5038609150e35f414c8a07003a0b5c1f8823514f61bec4be4299940e00746be82d7079e0fc49a6413d8016)))) (q (q (ReplayFast.packedGroup 6 0xfcc0b7896d122e243c49982391baa56dc9f194a289ab2664303839b12e20d140b78c5318ce14344c284d517f114565d88be3181a0d940f48f32859f14bc0d4852f019600ec16784e9102a14540898b7b0b9217c4307892510b614845e74515902a13a41a287a10b92044c4be85f10c1e248c4548b7b18222ed4550813b06ca10642e98be6859f032c2e4803b0a2a1c1c08985f112fa1af40628a230db62ddc6348bcb0eda216442e80a70fde448448082cf0b1e314a35ec5f10b92183c492885b1445145606589e9007614bc08985f1068a1e8406585c90c1e248c4548515181a04ec5bb8bb11c460d945fc85d308322f8a28ac925007614bc1e783450d0e0fcc0b780cb0b92210c28a452f81961b7c297824f007627a435e8b95022617242f684350bde183c49188a90d7e3bec47e8b8502762b2a35fc81b172d1af601d85c913d2530c21b86690d7e044c09c94c3086e19a41ef8ac502da25bc42587508a5f032c29786bd102a2e6235ecb950a5f172401d852f09d22054089813913460fb4608452f8c1238d42fa85c90d7a183a294c869115a174a28ac85b0eee25cc408854b1c9514060858d4a830f182401240cb957a061c1a287a10e1a181c0b785c90076182408983190be2183c0dd892311de242460b8a070196075c09788d90a9a1554246850b0b86179c60c41878e1e1c341a2803b030e0f4c20a87b900be07463c081d0882b1c34389834507f605bc3a687551b7229341da4187958206a41a2870d0e260fec29781c70d56061c2098d7506fa0ae439d94b70be20d143d085c90a2a183c49189250a0223bc484885b01961bec50881d7090604bc265854d085e279454b8c01082a2e9228ac4db0ee22f6c5e18b6f060f0f2c36c822f1115061e304803b0a5e061c1a2870d038e2b042f881a90e260fec0b785c90a52075c09788d928da08fc1da84090a2a183c26d83070ee114562f887a10b92248c492890910b615342ac85151422279421785211e86163c5b545298b92032c280860f09b614a45e1450192462494477885b140e28420c3c3450e1a071c35587ab035210443878713079e0b743a081c50fb21d142808a7d03ae12f428f818694fb35444ab81868a5f2b042f881a90b922acc307892311de22a429783cd068a1e843898a85148629f45038741019614241aa81d7025e174c52c452f8b9217c4559860f124a216c2978ac797fa20445fd4a7d8b9229f45214ac3879e1d02560c03b02252af630481b9157a1c4c36f85ed0e1a2b044c4c70f13112b0656086df130200ec08985c9170a17c45cb8b83170238ec17683eb0c1e391c7824ac18dbe260401d81130b9204e456093ef158a136c4ec8c4b16863012560c1391302172456284db17e2312c65c8c04957b00ec0898abd0e26261c56082b306fa0534a5b8aab970a2e045558b7c9583261c2e48ac306fa0534a5b8ac509b630145ed8aab17512af63898ac10076044c2f885c9158e2af449188a915972e145c18b8116fa2b261768492958f2b0401d81130b922b1426d8bf1175230145ed82ed0d864f1c2494ac58be2183c4d1892307de4d14ab24ac38b922acc4d183ef14852b0601d8abf930e044a55ece3b0c1d0c1e5b78bf1060e3012559c4db1509079e0f38ab2957704ec55cc1e923b92ade09d813919fd2ad66538c9f10ee32fa559c58f0fc52ac66f1854b19312aae1b28aaa955f04ec2a642cf82d20b3a556c13b0f463a52553c76b28712a9609d864c954317c47118bfc95332de462a8c7b17f50c1e1ad8306952f1e2c90e4a9586c2068a549c2c518d128963898a2481f70fec07d81d6945b1dd45164a9187fa4f32546c417149b025c11f88d903ad27965b885211789261e09d81391709239e09d88e692e7216c3bb88111995124e1f5849292db0f543c282a3291e1ba4526485f9b721c341a2868701d11dde726954d199914beaa68a7e871f05a42868f6d0c2e04341c745278d0e105a249c365130d0e3e293838f09251396087897283eb249442f852e807725b40fa803b2a6213922f9c5f313c9139638984e50eed27264e48e8c92db35f44b681f5187a206c61f4a619a56206c6964a538a96062c71c4a319462322a0fac1f512da27a2294cb6f17e230146e78ba883eb25b430481f50a5200944d4c9b7108917962f29555072914a66be896d03ea18144be81a9068a0e6c3db85c913322a34053852918a6206c62a496d8e2600ea473c35b11cd2456285891492430eec1dc8bb8921b0da41e082ed021e491228acb610a962ee218ec5152ae507d600e803b0c12180c1fc95310e26203438a8717121a21140fa831c921b00ec38986092a6225f4474ca65036521ee5ae80a716fd18362f694c30c72262218ec60d063a34f440f8d148c1b208440d8e911b7a3204659431d8bea0c7442c934527d6394c40f8e74863b0c742fa85c90c1a207c66585211bb91836486860e863b17d418e881b0d790c762fa89230c1a4d14659831d195121de2fa81c290bf248c492934510b64fac2a585211b4514be42d852e8d7b248c9a293eb181918364918925268a216c9f585211b6516861648c828acf152c2908db08a5f152c2908cd6884f04dc1f689a8852b0bac35e41b587d607a414a403b836a14bc6be860307ea20343db803b1c0a37ac40d88111c06381c3868931073607d46f08e01131a) (q (ReplayFast.packedGroup 6 0x24b45e749559152174c5da45e98f0a366421b85e904c90a2e29783fd0c1228120cac16b026e15940ca828d051653ca498d4b723b51f963f2936c82830fa40a0492f81de12da48bc3ef26610e661e085d704a60e649cd48fb926618bc9b648f585da07a436181431fd9225e44b88f50442081c94e48f5a4d608549114897a5d2490410592868427225c1098215045641da109d29d042642fa44bd2e9212a085c943488bab4642ba412c2fd14c61e723bec68700bd1d2e0068122882b0f64079870f08290e76379870d0e1e0e7232ec3c7111518e641288ab131518b63d08aa4871b042c0b0838d09a9168e31c949e88671444547438d88662142184c13706d21b0217fc59f0aa505ee1f283bb080223140b4817a853f0f64a66417b82160bb40bd42519b7651c447d4245848a1b9c37c81d5067a1df44d042458e2a1c5c14f417b9142216c0bf817b06120c342d18251048a0bfa1a5c77d03a9083638a8717041908ce2fc834a81b30fe4927871701b20e8c0ea877527b107b646185a929d907ae1d483af05ea1a820cec483108503ce387893080730b0c26e84830da617543f7816b0bf60fbc7408d8911e223d41c68231046623944b388bb10de225c6cb94191f76067414b80390cba1d2c07981eb03da18b21b3c7a306ce050c7cb890fa6f6174a47dc3c3248d1da61e190c10ece405a3afd2a10ba5179626e94188af315e44eb8341100d16be0688e8086930fe447d85af101a1c5448b43058a221792083c3cb0ed640b44b58fba800f0f2c3f782ed020e1d7c1828769104a0d24119800691df0f741ca86e90419233e1658402919317dc8b548b59b764cd489348758206486a42fc50d137d210e2fb952890770f64180482f885e478a12dc22f04b51dde7dc925a8ee3176c2a047518d561bc43a2435f87ce0b041af46fb90de282a1afc35f08011bd63688d1e8db71df40a544ad90ea12b2129c0a704a6148235fc5d70dae029c29089691b2d17ce2ef89f10361171633383328acf05b41ed896e89d314bc13280cb09d2159c45a81a90b8a2d2c9a289230bea27a4541860e8b8b34ac40a8d2e8a5f14bc0f381868a5f079c0658c15103231020f3c265019600ec0d4811303ce1c342f6898113122e2c6018c3f19722fba0f3c0cb04ca06a401d811307ea079c29787731aea0ae40658b8b0b8a032c361886b112630d45d38bd901a220ba2e2c0cb1805079e2978a8317de0b3c2f98c0317160d6c17683ed0d86154443b89a310d21e84456871306921c3c38685c50d62079c4ec45c593f62f622b3c9e7139109960f8914284c70d84160903114dd07c60658b6d0ace1b7c30384350b8a0e6c35f83d307ea032c01d8ac104c61af49f281f10f0a0a8c1be8d75034a19ac52b833110620494007800d097a233c0eb41f18be207c442d892513d2183a131c03b0196159c35f86df0c0e0d14343839b02de0f4c1fa86090b2a23fc7fb87b90e9a1d54adb83b50e0a08d41318265296e256c00f8d831036360235fc5670dbe1afc0e881c88d7f00ec36f85670e1e0f4c20ac345082a1ee22c4c3ed169d159e0658567102a31022b3c0cb187a159c1fa85890dbe0d143d0803b0226032c3898413180604ec5e08bd9174e18d653785c9a54206d22c4c0cb0a5d159e065803b022632f4601813b16da136c5f7452f987e2044620450186e21352274ce65102a399a26dc35b09ab14042a540e981d2152a219c59f10750b3e09d81391a0507d621884330c5907c65298a3081d3042c1ba8d4a8197032c1fe80e90d7e13547e88a1681d3032c0f880e91fa2542a074c1f10196172401d80e90a5a1c4c00981130be214bc0fa834503921e8435586ed059e13a430784d709b61d1464f8ca70572254a274c923124a24bc454885b1192159c2c48c8f09d2326a2c4c36d071e10ac5124567990a10ac64342cf8b920b3c26b84db0e8a27dc15c899f1b5627d470b42cf8c1e388c492885b2b123dd431a41f58b9207d416784db156a31ca167c5f10b12183c6378c7118da24bc1f382bd06da0ee451541f58be217240fa860f09b6159c290885910ba4d1442a959d1a0a33d409d82ce8acf36ac66f8ddb1b4114be3868db9291e28b2074c70d103e2a44389870f022617c436d852f07b203a44018415029514be2e4852f0c1e136c6618dd71c82382c15e836d154514be492892f10b623242b38ab1191a14bc65146db8e1e1c3437a8db910be0e743ad8a988d7f3694065452f86da0e3a0f8c0cb103200ec26a8771068a1e8438988190b9228cc0f881130be2183c49788c917ce2f3c60884e986c20e3a0f8c1c90d560644378811317ce17242f8860f125e23244918909115223bc1f38c4d140e033c608836102760d3474a935d071607c44ff8c5689ab542c065438f87760f9c5a341f19c3a3794721836107ca04ec54a8a6f140e10040f88954859f0db452740cb8a5e0e3c7e880cb059e285a1c7d143059f14bc0d4803b0a5e0b3c1a287a10c0e0e6c06585c909aa1afc274838f158217c43078923124a242442d89e5155e2d9a1c7c4e90736172408985f10c1e248c492885b10520e3c4f246bf8076032c29782cf09aa0d143d086070736044c2f88c531446303442c813b12124d7226ac607073617244b885f10d7a1354274881b0c1e2664492882910b6248c1c78c548d7b0d14343860707a6) (ReplayFast.packedGroup 6 0xb4c13b82d510d2142c2cf885526fa268c2ac84d7085a02cc3c582c68167057c2f484e904ba0df408a80b301e225e403b807902c6301c1b28baa851752dc2a4814d06fa2e1409d8aaa82bf0fd46ba896306fa1c343878739129e017a08ac3f512c61ebc49740ab887a15240a685e909d218240d9825d07de0b4c434937d10aa04e41fa8d750be20a2c49680bd296e040c08a815f00f203943238077085a15642a987a10b3e13fc4d180ab09ae3822145c3f5051514be7189052887b17a4218cb99102a2e5201ac44502f2046413f84310c1213a44be852f0b7a16b42a4814d02722a1c07285730b3206cc9e083f507de0b4c43488ad10aa04e412e8841023e02e42e384f9079a0d54206816300f2270421e8467006a1d122e3c139079a3fa417585c710222ecc2498c0e8b8f13148998c6b06f614222dec549029a04e430485950ae703940ee9136886304642228549029a05e413f852f0c124fbc2ca8217088a04e40bc811901ca44dc06884311036312a297c52f0a9218240a685bd296e171c2ca85ad0ae620440758d0b19a633841b281e90576476c20691d88ae734342b98cd50b92338a2e3c5c71022343455d8cd48b8f03ac6858ab919a516f62de852f8a5e032c53045bdab1a25da2d9ccd310363342077c2dd08260eac3f981b2806b03bc01a891c8b5b1a8c0d945739a1a350466a813b0f4629ba222c113088a15ca2c1c5f524b6137c4324537a4b6529c1a7444584fe11140bc803b2b1a00746be85090b0620445e685371895160e6268537179d111601d8603088a35f44be457384fe35f413f81190b0615ca2cdc0ef2675160e08c803b2b1a0aca2b9c975120600ea271c22f05765382187c5c7061d13160688c4c88df034460b42998ef21ec4387870d0532017c35587e28303496c433885b030218a2218c0d1189100e60688038882b0afc6214397977a0afc60b4319972a138c5c642f9897e26f20bcc17917a10a8e28681390b8e17d40b584e30c1e268c4918925072e4d1448488bb0b7a065a10bd58d03cd05e60bc827f02320a8c5c082f90b960df41e68d7d1f260534a5b811302722f4c38d8b4b07da21a44d1885517b62e7426f83652a46476c0b186b1042e47d2151c2a302f10be6151881517c50a8e2f48be684ff0464127417982f209fc0f3958d148509fe5f1881b17c905e60bc8a5d11ad05e62978f031452207c2b9411984fe06a4132827f0c0e111408c817917c620545f3428b86fa3e8208cc17904fe2f440a381a90c12099452181c90b061bbc08c427f82f20a2c5ea41f1819638f20bec75705f105e60bc828b03e205f45f58265079e0a445fe8811102a0d145fd8bf90e820b741448b9f185602245f487d90fae55dc3c241f18c0e05e414581f104fe2fac5fd8265088a20445fe427f851605e40f881a91fa2289a0f8c60707f605e414583452a5e1e843d787ab02fa2ee41798beb16ca044c5f48265078e17c409d844517fa10c440a8bf317f207240778bf10d561e1c0f8860f09ae27cc2c7862683e3248c492890910b61564237842f17d905f60d48bea82f30c64151801d035205e41e68345082a1a1c3d08147158651043dc875305e60d5416e897103e21bdc2848a7f098a37c4081832104fe027c0be885d10aa058409d8a58898b13146088c570276243c2a644c590220f2c6078dd118a90a8e0d481f10c0e11140bc897d068a1a1c3038445035205e41e683fb02de182438694b7098a1ed419e80ef05463ed428a85ad0112166c284956f0cce569a151c345079a05e438684c5296e1e8430384450352103415182eb0a1229fc53d8169045e0f1c2d9881106f630441f581e91f5e18e22d9c22f18d6303c3f783eb0b6606d22d6c5e31fae14443c9892b29b6151228ac4f90b59131634383fb02de2a32151c60707f605bc1da8fb7012e1b347eb81d7047e003c8054179835207c430384ff0c0a160c43986cb0c621ebc1fd816f048e0ebc0d48d750ca20a8ca5b837d1afa282430a81130f4205bc28a878b27fe1ea41988179098a2ec440a8bb48a2b0bcc2f88515115622c442d89050c1e1a6c40a89728d3731a45bb834f18a5145628a881518222ed409d8a6e8a2b14546068bb1025e29ba30ac95714a918160d481f10c12181c27f83fb1aea194408c82e2886304ec9ae890b10b60d3c0c58bce880f314c40a8c5682330fec6ba8d7d0c0e13fc208837d03520f340e48a030e761ce43c4861508f2164c08c84b72b36213c4bd43198632101c50f441587f605bc1a288730d0e08e420b4407828e1cf218cc28b0632105450b431997fe26dc1a28411296e07243c486ab0c1206ec08987bb0c0a0c640ed86f114d623da18cc64f0e36351460b8ba303d249f49399279086210bc34d893b2712208c3fb927b0dde19ac3998319080d18160e486ab0e6a565c16f45bd898e26f2043c60502de021c2448fd688df178c237914b0b7a21d42a2478583d249da2c1c3f3082515ce40c8e12882b0f641fd878512da200ca6689a4828f14b420a409d846e0272043c6050f16160c4f78511010e26d43f18147276215ca4c2cfd104c90a2e1458fd11b490a2e1458a3292e7138c626495590323932145c82110320a2c6348bf907b21e1421b94cd04c90a2e145852f07fa18245f38c1106c226dc1a2811303761e8409d895510a2230c0b0838f0206))) (q (ReplayFast.packedGroup 6 0x6a453f819b14f625c42088a5883bb17243b7419b803a1c4c5218431035229fc179954d10b2223c284810b045e0f0c1b882bb039e14041c89390818f26040d9401d8862085c00e4087845e14841298859039e4d1492d8ba8803b1c4c21889e1010e290c52c83eb0566031c0cd886701ca0fd400e81dd0226180c49c880c83bb0fac0b582ed0a9232e40a1814d179a3cdca1640c783ba290a00ec3eb01ca0bb44b8801d05ba2b0c65c8143029a0d54635855f1e6e0f140ca9130810f1c4c3048087036502765e9841116c5021e21880e51afa044c38789e1029a52dc04e80c7095a077c5f3956517a62e745db83c5010e219c43483ed02860d640e78bdd11424df45a782ff0616040c41e8bd683bf05ac1f7925b01a2219c436882903be2e6c5d08bb5078208bc17687ef073d077e17d835d18222eec14f81e702720dc40e78c072266077c89640c797322e145c08b7d16fe0f140f4813b1ee2101a04ec14d01ca044c06384ad09b613045d081e710ee02745d544db82262f9c5e9808703ce02745ee44c18226496c1ae8867182220a40f3829f013a301a256cbdb180a0d745d440c7829a03943048b8517022df40f3813b03d20a2404e859323b9027604e8289125a031ca1f89cc8863061c39e824f136e1c4c0e4834502260c7435587a10be212b460b8c2317aa2ffc2e583eb05da0d6c09d8e95086222c460c890510ae183c0b184d709be01e4ac78c12895b20641dc84ad14022f9c09d8263176911be5ea846f170d12fe1dc8ff8895b304440c8bfe888b1be4373833c887b54bc1d4817d07421ec42bc89d70f0220120cbc9650eb103c61e587ef027205a4286810d1eda56cc42c93451212210c078819683e300d421e80d903e110f64aa8e248863515c2a644118b9a0c9a203c2bb039e08bc3f783eb05da0d6444387f711710ffe2d793a7122d0d761ac834b87de23d2145c6c3028605ac1dc864506ae0bb414543278276136a18ec41106890bfe2f884df085e0bfc4d143178b56132a187c7510391072e38a83fe8027004c0e54253878e094a17cc5d110bd0b562fd8ae880430f6c01042c99b8212b2163c3eb09c50abe3778514853f174455342338bea08ca0bec7ad063902d607f817c813b02d404e40cb891e032a093c127100d0a2e1f58564850b1dec004402182da008213fc171116d077e26094fb286e077a12ec0a7177509661768fb90d85094660284df1801072e43c86c5247106f605382ed06ba1da20c9c2ed06ba09420aec5c11f6d05164138e7c82432d0c5ff40f18326131c2a940b3864e0a1201dc2cb05922e8a01ac0f1016600ec17d80350c120fc43c8812109d20c5c13241218f220b5c0ae81b281e300ec12740b381e200ec30480b30371021e28681390bea05ac5a5808710ce21a46bd937d05f102ce0a280b3007604842188d7d022604e40e585cb102a06f43388c0d07da39f44d141bd8396205405981211afa044c01d8431181a20542e581390bea05ac1f68b4b1346219c434937d18a6312428681bd1379072e0908c69016604840a28d7d06fa00ec3048259023e19c40a681cb01120a2a12cc0b3024235f4089803b086225cc12c8e6f054639c212cc08718ad072e2758c32828b00ec36f41218bd202ce05984e9016652c413240fb878e0964ad040b38c1200ec0d981b912fa0bec059803481b70fe40ea82a1123902ce1e693dd086e1be41a5408787da0c3a01dc08700760bec01a80b305f600d401d808707ee25b427440b382de212c1a286fd011e565a043c0b327de13a417d80350e260bec01a80db0556036c04381a905d1021e30482fb006a00ec06d80b3010e075c46c83f70f1604844b181d5068a023c20882a727de06ec05f837d152e29542838e7d262211547d98a51053d036e05985e327de00ec3c582fb006a0fdc3048d751352051406d81cb0a26559a06dc0b305f600d41fb803b1aea1e2c30480fb055e2a6c65a8a690a8502ce01d80b305aa09fa059c2fb006a02cc13f83d704ba036a13fc609037600ec17d803501660fdc1e6837d0556103a059c03b01660b5413240b3858e0bec01a80b303523fea059c03b05f600d430488cb0c1206ec01d8d712aba0bec01a860906fa10f408985f10c0e13fc9f281d701661c543d081c7011e09fc097851f0fda164c23c84d70c1e248c484854d080d10f617d803500760fdca9742c780760b1c15782d59df613a2163c2fb006a0fdc01d8d751ae21c4c50b42af80760bec01a83f71aea450a14fd40d1af104862f18121097a40042a2428b8a0e397a13fc78903a908ee2299316837b12fc6bd40dda17a414c2a790a681b70fdc0b780db01ba0abc4ae415d846a06f201dc2fb006a1c4c0ae803b0a920bec01a827f079a0fdc0b78345054208ea13fc609108a0a7c4c2415d82ba06a450f415da28600ec2a482fb006a0fdc0b783cd02ba0d14157823b8e2e105a0aec3cd05f600d41fb840f007615241a281d701f61c5c47f84bd1e2651040f1833301924fbc4be40fb875e03ea0a2c25d03750456984854f23f900ee01d80f185f61c4c01a403b958225f44a5803a81df51340fc40b380e651aa01dc2fb006a1824089803b03760fdc0a2825d039608ec0ae40ab8df6245a01ac27f006a04640bc84450a9205342f484e90be2182405580ef01ca52dc0d985eb02be1e8414583ef0272) (q (ReplayFast.packedGroup 6 0xa7a1a0c6c71e390cb68de918f0416461210ac221042a489218cd29f24da081c975430f87960f145b2430b8b16150a17fc899087611d2179c07300ca11e2170c23527e64da2161c5751f3a15da0fec5fb07fd00e6331887c80431abc15986b100420d143e78a89297606b401c86b10d5e0acc01083450fae06b417387cf151252ec35481fd05860aec1639271255e07a460887f725590b1ea75836517fd0b0e35886af056600841a281ad0f9e2a24a5d8bb1176a205c5d1403997ce0b1c5f1402180421aa435782b303fa190c358803883c30efc16083772399021e1de84471ee900e615982c3010e00e45d88ba9099a2df201cc03917322e545c281e9102e07845c34039810e039401c81e903c20b9c15d914d0336034460b8817189100e64cb8c11181a00e460242c385662e745f38be305860b1e40b8bd485870acc5f38bd917c61b4c5c08bd3194235f443e87d70226050c19a82bf86ca47da15dc2c30582307a0f0cca11afa1f5c15f8112810f03945d38c03187a30d45c581e9058603448a6829705ce22546be886d1236044a010c6a90d5e0acc0fe86430d62164431182a3010a2c2c15d82e1018a07842388d45004224841b58a010802230c462934510b655ac0438a9f058e496c5078bd8858f284461a4087973e2d7c5d38b9b010e2e7215fc33502760d9449842bb854652c2159c8f3053d0a8e2ef832c853f0fe415a42898bee05a42868ef91072282a140c88b05024c7c22c930285031174a8c420d803a08340ee401b803a22844448bf71792006c5d7426584ca363c3b28d5a84cb1d8c3b38d6084b31cc4140420d841a3192129ca9317cd094600e870883e300740f88c1c849f1f149964217803a3192106c01d102e31820f8c01d0d65079e00e8be083bb007460e4187803a314460c808518ad05e6a698b8682bf0b2c5e24119956e044a065c0d116dd001e1f580068173529c81d403596de03445b1401d806a05e40c3882102be032c05c801d19f207c408c4187806a07740bc80cb017200746798187023107760af80b9143105e60af80b9143d057e065801d04a2057c40f8179170614b45cb417982be206412880cb003a00d467e415f81720944065801d006a33ca065c1910172093a055c16b015502e601a8179017200745fc8b8302be206c08c8bfb01b2032a0bcc01d02f202e45fc881b17f651245f98d7d02260a8c5f841798172057e00e8bf9102a2ff205cc035042e02e2065c01d01962fba05cc0b904a200745f88bfd170607745dc81e70b961c4c14481790b062fb205cc25304a200744f08bfd1706077406585cb1afa2fbc089820d268a248c30789f30e2602e40af817884a71b7c128c01d0e2604620afc20d10d24df443588930be20fd400e825102be35d43d082b904a6050c2a685591756310c26182c684a718a4602425197e22e7c5f480d1058d083600e86c317d230143b9925b02f1077600e8ac6822f0d5c25f40b98d6213e42dd858f022e11d403480b927da272c8a2419b898a2f9a0c3c8fd01b20992010cc17177a2da460a86bf183d007600e8021030d0516a4c94a2803b008400e8a16804305140cd8145004206a46be801d0226077440a8b7b082230420eec20d16ed074638a81d310e21f9a0a2c0210dbe07440a288151afa044c00e81dd289223f421b82910eb627a412884e5171d094625682a317ba301c1ae8baa83bb17c45cc8bb506e204e4274892d017a040c51a8b4f07de2f9a0e8c145102a00846be81130be21b7c0e888fd189a2e6409c82a318ae30441f686c3067621a4081937d05fe074c4138c3283a3008436f8145102a35f4089801d03a2512421b875b03ba2e3c18c84e483bb07745e282a3178507762f881dd0546070c60241dd882a2f720e8cb99179e2f9c15f8c4c828b00846be81130be200745ca814517621b7c065813906e230f449680bd020628d45a783ef17c505160e8801d172a00846be81130be2077447e8c690272172c60683ed10ee0cec4d18c530206074c0a2420d882230320eec01d16ee0bcc5ca80211afa044c09c85011761074600e8bcb17c608bc5ca83ef078200846be811303a20b4c433882903ba512421b8c530eb624fa0eecd7d02262e541f78c690fde027460641d1803a2f8c5ca80211afa044c1798ddb16ed02760b58258804300740108609108a28e41278021804202740cdc94b1309008604e819b0dbe0fd40e882350e2e00820e8c09d003a066c36f948b29861824148850513d210dc4b883d305f624ccaa0868b06a201ec10685b303ba0742106ca4b081a29d20efca65022507460658d82833702741e9801d12ee17d44a1899914ca044c0cd81d1181e070c1068c5483372994089801d03ba066c5f241dd886e530c334801d0c12206c6248be302720dd492d83ef295e21a4081885526fa1fec0b182ff05fa2a241a088d300f211e461741d1903632e4606419b98ce2f3415f8c4a813b25f400ec431003a066c0e481d10862066c6be8113003a1c4ca5b81c9068a1a1c0d481dd05ba2b0c378830f14d2510404e84d703be2dec5b38b5f03d2108494c41df8be2388a0eec431033635f4089801d0e260d143d081a903ce02740ef8b6116ce07745af41df803a066c0e486ef0be21aac2188d7d063a06a4711841109ae09447f1847883370074218819b2b1a26120cdc01d0862) (ReplayFast.packedGroup 6 0x319ca988be3032a05c20c7c191047a06c41ef811f047a307c1b683e90772111c0c78c53021e1f7c13a8be3181a2d3c0b882ed0b5206520c7c3df04ae044c223857f047a307c08f87df060a0e545858be3181a135c0b8818f1bbd095e11e8c1f023e036cace8c5310d237344568c671c32303211ec085088d063e22385ff05221ba461e833d0492312208fc11f18ce2fe4223825716ee17840d783d7183e0de413a881318d220ec3ef94c307522f8c606823d10d24d1442a88c302c20e3c0818bcb031e09e41c2832a84eb04dc606425784ae111c08f8c6717f230341b489d3183e0214650827518d21d345f183cb03aa29b43c98c5284af2fe40c882bf183e095c0a68bf9057e307c22381af16ee095c09781e118d20f2c08f8c67181a31241f683690bf629b4ad98a7118a50afe2238bf903c231a408f881318cd07862ef8b12823f2fe4606811f17620afc60f84470c4631a4a98823d17c64d1446181e0823f111c15f819103623034181811f06971e2c18dc58d0a850c0e223862318d2314c08982bf183e0fa413b87a1077e0d840a0829f17c60b045d842bf83220afa168c1af16ed0afe2238ca1066a095a14ac813183d095e12b8be3181a09d61228b95088e32843d08137047a21a44568a6f1761095e1228b95088e06bc5bb808518d20fd41e68bb1189217ec12b840f181a0d541f68137047a1b84ad9886710d2314c081885b10aa0a4c04f958b185e36bc61e82e11445095e2238bb1048a2e5465087a107ea0f3420682a1181a0fb409b823d06ca3ddc4348295076909160d68446847b4fac2fd8c4884674dcc9ab81d68427205c40e8eba84230434251420fa42632820f6c3bd19b907261a287ab0d0e249c0e44171826e045c0f686dc81b70db40878d9a811b079c1e0808d06ca12b2059c6bf06b9023620583c10166104416d844705ae101c06d8217101e0d64046840d02e2073c920808b07e2083c4d8923e841f1c1c394807b095e12a43f282a11016170c0e1c0b50769036e206817105ae101c1e080b30822073c16d844701b60d64a45947481b7036447e843b0b420ffa059c0b3081a05c41e6832b05d612b419883c1011a022c16d844707e20d740e183590d2e083c20a834501b6437433492e8841f0fb409b85fb27d621a44568f0507a20d320e1c78901b502ce0598359081a0fc41e683c1011a022c0b881c3036654bc1a28607054e0aac06d81a7011e147c7c741c387e2040c0d484152a5e13141198589095902ce16d84470166203c10b40b3881a0fc41e683c105b6111c34b87bb011a022c16b93ef038602cc18d823d041e1834122948b0b2a4b8a107cec50365070e2038803086e29241ff843b018a168c0539108811b0b5c20382db088e1b4404686d5042e0f4c9ee4171881a0b5c0b888bd22821254a7d82db0782083c2038447011a1b5410b83d3101105c60b881c30782085c10883ff03520b6c22382d7080e1b541f8880f06b254bc0a684ad098a0afa108c1c3042e0b6c22382d7080e1b541e08171039a0fc415c880f06b2258c38b94cb08761c5402f866d0cce1fb4108809f04ae0a4a108c4b72302083e153821283870ae40e683cd02e20b6c22382d7080e4f74a61843b29960ffa0b8c6d10782022c33583cd01b50386070917923ee056c82b40e181c2468c0aa909481c305640ab904881bf10441b883c081771874056c52f23e502363b684430876101c36b844680db13ec3a2402d85560e9c1f8840f0556002c36883b3074e0a1c1fe80e1048204f4ad4827d238e0c0c056806d00de00b420c81db064202347aa8f571eba3bdc10782751102226c168871b0e42256c7b3408d86420c0c00586d10b8216d4259808d14be11b4264408d838616fc6f8816d175604345af402dab5202ec00586d107660e9c13e817102da16fc14391c503ca048c06f8df10c9e13cc0058f551eae3d9c77b8721011a00b2070c17302de0384155800b0da205b4acd8a8708861c4c00586d10b8216d425d876c83bf13cc7b140df8f7e077c00680ac806f00dc05683b3074e002c36880de83bf1efc25c81c39e2a3c2c77e82111dfd006e0d48415095a104400d821703be0d64a2484210bda10d42f781c283bf06a420a8cb903bd006e20884ad035210541fa835d0bf613a400d84ad08220d6c1e08d7d022606a420a87130696079a276c209078113a61ac855119720f463d08243aa5a044a00dc44707a206a420a84ad082213b421085e706b60f143fa87ef07da203c1ac835d1afa17ec08984f5113e259427c8103031e027c9f58551013a219c3d084ff0b6e006c28084e90daa24b4203401b882217543fc843b125a101c121801a8a03179c08194270eb6151227cc4f510a206a420a835b026e058227ac1a9082a17eca7644ed86b60f143f782ed0ba2043c3b5830d113e22944759535022613b4223880f1afa0d62276c137202213ae38981e689d3111c10b86d3087513961e782dd1dd1138e910820f20cd137e2fd819880b3116402c44db8bf204e4325401d803a291221cc01d0871016600e8058898b007451f44c1803a3cfa25fc01d138912b600e8c0a888f0074630443b803a30ea218c01d09e9108600e8c50882b00745c94411803a2fda203c01d17910ffe00e8b74878300745d74391803a13b21aec01d188d0d6600e8c6286af007461643518f42))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c38981b381b2140a0b2c5df039103ce24182d481bf0204044806908e9006e00d80b3816606ca067c81d023d02ce0dd80b306b20ffc0798355036a0f2c1a287a1019e10443b283c102163d1c42e8855114620cc0b2831104461f32067c359101e047c38981e7095a0f040f494b7079a0d7438783450f420d541f9816f097e10340e68421039e09543fb87610eba033c54080df025e075c4ab822d00fa0d5c2c086ad252d08b683a94ad20ed037e1d98e21080e040c06f40cf83d20fac3d08113082e04ec2fb822d0ba6388445788b1021204144498911053a156406784c70a6607d212ac1e904aa2a04089813b0f9a257c2e942558f264a7c3568667011226520e7c3c1095a1c3c34986990f8a0d5c0e785811502007c336929a839f044ca20813b2772147c8ef41cd87961d8c1a7885910ba1d1c44788a9106621fc11487cc836b03cc0b780b306b20ffc10b83d3036a4fbc21080c70782043438d8697068a252ca458687081a10ec38d835d0a0a137435f91b7080e0c54190896f14e506d610b80b307fe10441ac8607073610844c684ac81e70fcc059835907fe03cc10b83d3081e023414381b508220dd40e6871b10f2181c32086310d8a0e6c3cd95b6839b0ae410b811f2b1a0b7421d83c1039e101a0dac0f3042e02cc1ff83f307a6103c0468359028e252c08f84ad087610942038f4d22da211c1e040f381660d641ff880f023e1c4c1a28ac30f4203cc1e68f9307820ae439a873b06f60f0420381e7045e0f2c3f78169095a52dc1f581e9036a4a1c31c88910db20bac12a843a81e702cc1ac83ff101e047c561840708221d94085903b10ba228c1b983c081bf1bc40ed8793249502ce0dd80b303660ffc06f84110832079c1be83f3095a25b46be94b7042e044c1e083cb02760d940f486c123b6108428f8f1f00fa4a0c2c7835681bf02cc0d980df095a0ffc07986bd042d03ce085835b05da176481d939b10b222a46be81130276354c6e984ed0345037e25680b303660ffc38d80c70bb206ec1f9841308220f0406f82ed20764e6c9c68859039a108445481e729de2b243d0812f02764d8408940b3895e0ffc20381b3095a02cc20884b9023e0d7435f843b129603cc10b44b9895e047c0d981dd102e28e410b40b3895a02cc07dc3e307ca0fac0ee808d1ae902ce257811f07fe101c1e381b302de05a41fd80b3087635c410b87ef0bb2205c36a81dd079a35d415c808d050e08bc07d809f11f621e424486cd27fe0ed421082eb10c20d3a059c4af023e101c05983fe89670bac12a40f38bb203ca257c40703661c4c30383fb136e079c4068113095a1e8409d863507810e66816896b0eb109562ec885b04aa0a4c368809f096d01be037946a839f073c1cc41f183ba12b41df836107ca06e420088c3115207c44db87130226079c1a2813b0f420c3653783c0839b08d41f883cf05ba073413e89af09ca1cc49b180c1027a25348ac83b513b6291a063c217018e009204dc09b0769031e0638216828b05141da40c7818e047c186814708290e0e9ba899a861b047cac684ad0876006c20883ff05da0d6c08583c30bae44fc42e88a3061a1d6c6dc840701e7373c1e040c7823e221410b8713018e12bc3dd819101ca52dc256836903ce0f041ae81e901a2453c897838301e60532063c191018e0d62257c19111d213121d9c3f50c0620343d0875f036909564b3888907921ff47728254817302e492d423baab208ec1d990a684cb09942578d9c860704e409d8d04859f0c0c1678e62895f1fd41328d8d0ed6357a24cc11f0932353c6c244998daa1b4c6a44431893239743528430831f2fe4085818e8947029c89044a18e1600244f589d52349125690192d902b2429a236d2cd25ae113c84742d193ba0b44610445587b6504a223c1dd03ce0b041e044358df219221f4c1dd0822079c25683c107720d7caa884a0852b0a5468743d7829a340405643d19d5637fc0688d20878b1bf4a1a43b388a242da1d3c07b2b325174838423b88ba08ea1caca63071b45b41a5c021203d09e6aa787a684174a241058318804709e422a893d00450d0696992e10932442a181c2cf026e34a2168c37706c235aa15fc7010f26150a14ac4cd1cf50a2e08f880f1d1509e622a827908b2112c8544279a13e114c979427581a2498c48b42578766247a11ecf3d08f5059e4a285df0afe14441ca8305151e06c40b3834084730eac11a823910e60ad20c7cbf9021e331a08fc447023e2e540c78c69047a06b460f860107f6203441d8fd10f422fe45bb8c0d06c2091609d8194847b08f46298447031e31a42ef811f172a044c0d681ab183e2ddc7ba885d11460fec4f8883b136e2f2c5fc8c67121a303211ec447031e31a42ef811f172a18041cd83fb13e220ec60f81ab17962fe45bb836d181a1d0c0bd4195871a167426a418f888e047c5ca8601031e307c1fd880d0f4206ac5bb85d9032a319c4db8113181a04ec1f2864d17f20d841df8e210d82040c1a58c52832b0a540c7c11f048a2e5208fc11f088e063c63487ef032a044c11e8c1f181a3a1c14587a1053e2f8a11ec195022617e408f844719421e842a88c0c832b111c0ca8c1f05a2303409b83ed032a307c0c78c69023e111c2ec864d0f423282094c5110a2e04a20cacc0d023e0db41f4818f18d20f143f782ed1026) (q (ReplayFast.packedGroup 6 0x1faa191c3230fc6008433f93d48677042c09b80e90b3a0cea19fc8070e7e2002186c4f700350a5e11a83cf05030fc41da42438d9e170a0f8d3d701f502b612181f1015909f61b6837917f5098e61f83791829094621b87db0bbe3cac4ad873129850636009863d070e02240c6424f8abe2e5a106c38505a20832121cf21015908ee3488685004508b60c68012842f0a0423f80128427139c009420d841a1cac39492a6841b4b7c39792aa83e3055c0ac904683d3126c73941dda90250bc15b41cf905e004a017c42f002500061c8801d11f2000401741c9a74609f20dcc10b021a36b20d4c51f126a069a0ccd08d23de05548ce418d88da54ec8458453259501f603e801281f711f411d801281b30d048818497220902660b785c30132069a011c4790046004a059d5950025023620f8012804b15642d285568037009425680b30f42006c1ac82510f460fd4121401b81661e841a281b9095a02cc3d08345082a0fb400d83f506fa35f427f8d75098a05342f782b9011a06641ae818d10d603444499133067e0a5a059c4ad003602cc06c80fb036a044c09d81c903520fd420a8d750bf206640468869115a0c320e4c025042e08340f88713088d06d66be8a0c81b3009410b835904a2203c08f84ad016606a420a813706ba17ec1e093eb10d222b453784ea804b02cc256801b1df60d6401281a927de299420a84211686044a00dc01b0372006c0ee841106da03641068713068a1e841f440d99fa202ca009c01301b2304a0a4c50d119103661ab81ad06ae02140a480d916d606d481d8c32836b2fb41ab8085171206d406c8b6b029207241a78c28839305241ab80d916d63acc7b6810d0712300465087a104ee3adc6be8c31147a17ec75741b581b22dac0a481b502063d1c9f78c32836b0d5c04281b5186207249a487931502054c61941c99942176ca3d877f0ea615120dac5db0f160df42c68fa901120f5a0a4c149171221649a28c0127d617ec6134153901e047a0a4c1ad06ad045ea80824e81b303640d7835681b3304c009c1490e360d5c40e8c311802054c3118bed0026052406c936f022e231c42a83570b1a161c61488e70225054e0e48148802703e4009414982a630c44098c2f036a05246e08c32836b06d40a981cf186106d606c8bd702920a449d28153186230041b180d91bd22dac1de8401118a216c617835716d60ef40a484fb1e061bcc1ce84911e0212da0a4c357036a2dac06c8bd703562e240f4814917da05c4600414986ae054c0da8b6b023e06ac5c48c31029230cc9f782c91852044c5a18c008293054c0a441e981b22f5c1ab811f02a630c415e8bbf26aa073a0dac153186206d40e7c813186506d606c8bd707ce0d5c08f8c2502ea054c61883fd0bbe4d545df822d057a100c368836f100e0f645f641539802054c5b583bd01b237a40f489b7068a044c3d0813b17ae098c5d24153823e031c6198357039e054a043c379010d03661b980d88293204c61840d986ea06d41fc835701b222340a4821281b3264c06c437586ae1c4c1fc80d903220ff475c888d036106d6389811f06e60fe40da8357184a30cc4468b6b0d7e309a1b9c71303cd06ce20183930cb9036638980d9023e0d5c40e8817186230cc38985ff1fa206ca06cc3f906ae1c4c0da8d211a3a207440b8c311a4603644468d1b0d7e2daa0dac37306ae17fc38983f9101a1e840da83831b8e207440b8c311b92188ca988da706ea370a1c1c71303ce0d5c1fc849f18650dd67438c00836b0d5c66d8d21093e06d21b9c35707ee2efc389811f093e07220d9c1b30a7603641b9406d8dee01b2127c3750f7a093a1bad32b0f824cca1b9c1ad1826188c00484910bbe004c4f88a6918021d24062836121990d7e09d83610d810c562d8944a858f17f44d6429d90f62e2a0b2c2c71745031e3fa871b018e059414e898103610c465be8bab173e036c5d1429d8fea1c6c04280c6852b0d9470a4255983231ec5f5422d96d6304c5df8c250c222f5a0ddd4c32b6e52ec0dd41e996d62e2460083bd184e2f5c92d934511860d7c5d241538e1e0ff42f081531f32088c0f48c3284471ec414c873706fe1faa0f4c1ab0e2630041b08113077e07a20e7c7f5039e1c4c2c3811303560efc600836103d30ff45c495610281068689991ef23ea13048f841498342205c0d581a10e3630040a48587022604ec1b083fd029a30cc47e863f05224dbc17291e0834330040a48587022604ec1b081ab029a07a4619888d11fa18fc6e081a107a244ca0f4c3bf0292161c08981e91711052632c814883d330041b083fd0282558415c871305664d3c05e823507b6286a0f3c817023d05260e780f98bc23e640d5816d0bfe188c21b953929861dd428184a90962170c3fd80f912b2146c0a4843c839f047c0e4c817186506d640b8d2280272dac0428b0b0c4606d414381c9039e079c27d81b1269e0b9400984910012465a0f3c1c918020fac311836103d2079c162817b133e175c6df41e99b4e2aa471541e78bbe30040f394bb100a0e8415a952f0e661e8475a8bcb057a254a0f3c75b0f060e0c74285d71d41073e04285f2839302142ef81c91b6a4d5414889f11cfe0a5473c41c9980202143118e1f05da0fac2ef822f106e266c3ad94bb100a0e8c1d093d9056a1ccc3d78e7f086a109473c41b59616) (ReplayFast.packedGroup 6 0xd7409f91c9050e2502031c00305ba10b40114003864a006c2c28003045616440318081229206b41c2422b864a006c2c282dd0456000c1d9826701850ece16e9231064a08ac234922b0cea48a400d8585000601ec39481fb076508ae91383250036164416e923120b608aca9240918cee024490a43b3a38e4362192c32505ba48c482d839b24510c9616e9231230201ec1c6922885bb0b74a1e905a85bb006c19283b305ba48ac1c49229003616444ad866324661c8c02c43b3876648a21ddc18506710d76a32835c87671c6c02c873124650b761cf82dd00f50e7e30e801a85bb119c0a882dc86bb05548be43258c3a01ea16ed05b072248a216dc01b103a047c9aa8211902631020c5c4fd077503ee1088be681570b7416d80ab06ba03ec5ce8bdb176e1cec192818b17b10c9600d82db0e760c9465080ab073d0d76055801b05ba0b6c0d7808519422ed4192873b06ba0e7e32c8089073d0d765e78c4d16f603146208393014e44741ae8c6b003e09e4089802f222503ee39c80fa860f06bc00d418b87261b6418340fb803603ec16e82b9035a062c5cd862916f9062e055801b01120b6c0d680e5081a1c3439d8735194203ec16e82b90766062c03e80d11e463ce4336814a876719641cfc461004503ee5d480ab05b6006c192873b01f6312c1ae8c05081a51e207dc01b19422ea413c94b7180a022407d807d0fb23c7a183c08900fa1cd485942f9835a006a0c5c01b17162dfc1c98483045e062c0d78b5c83171b642ea83b30cb60952055c01b0bfe02aa06fc0df042d02ae00d808505b6006c0d680e5081a06bc0c5879705ba0ae40558585003e0be4108830716fe2f345e18b9b01a23ef2183c2db05ba084406282b9045e0c1c15c87350c522e2c5ae86d9094508465ee8b6317ca2f641088bb6860f2dbc61a8c4d0a4a1972055c01b09fa044c05586b10b22189c3f540ab85f202ac5e28c3716e20c1c5ee40ab815603c217cc0c518d631045e78b7b176a088c0538fa48157143417c8b6f16ba2db409c80aa85f304341a7885910ba4d1448094c705f22e5a0c5c01b0f2e13f416e82db057256340d683370b0a16440d7840b081a044c078818b172e2e645ae8b8f06cf1d8c796418ba98e219c42d8367179e315c0c58b7a86cf531c4368867075a0e7c5bc8b5f16e20d9c5b3439f8fde216c1f7816b20760d3c5f98bc5045e12cc1cf40f197ba2d8c5c08bdb17ce17442fc80f087af51cc69888a68133026407143d18fda052c3f543c986fa2b0a1e3c0890045009e2c8878d0e061b140a58026878301f43a343bb8b0a251a1d9c3c72a290eb61e583c916c10e5e1dd8140860317fc00d4255814e1b642524193811203ea0a5c74d0ef904860a581130326305412a94cd02422e1a12ac14b02260eb428e83df07b209545b441938296044c0c983df07b20f745b48beb116a2ef20c9c01b0296044c286830107f62ffc3cf8b868297006c5ff814b16d20b247e8888d023e2e1c1fc813717aa064c60a833f83fa305a0c9c01b111a0fe45ea8fd1170e0b2408f8291072d052e00d8bff0326177c28e87bb02960ecc3a68445067e1e3c51b43b382ea06f61a281b08297006c5ff8c1502960d1414f8b8717aa06f45de9355143a047a0dec3c70611052e00d8bff0326177c28e87bb0e9a052c19f88070f1e0f745f581bd1779052e3a687b700361ffc46a814b0fbe2ef408f842517a9064e00d85df0bfe20040f08437100a2fac5b483a107ba20345de8193022611145ff81bd1829064e21b8b6903c22fac0c98bfe875b1d6c3b3876317d6078461143ab902e2dea08ac11525e10aee5d182bb17a901fe224807e8753112434f43a388924fea1cec4492829004e22f80128737116c009439589c2004a1c9c4d900250e4622c8012871b115c009438988a6004a1c1c44f00250dd6226801286e7112c009436388ba004a1aec69900250d6634a8012813b0fb404e425b82d2096a0eec68903b90006228800086af1ce41c643258e720e5213ac5fb04e902ae2fd80aa85fb115c2184279803e4e4a02cc03300b108ce231823280731cc401c40fd8ada03f20f0c1e1003509a641d801a84bf188c00d423d84d2097a0bdc36102f506d6a0d95af042d05f600c874a81f310743cc401f8f6235f400f81b50b0e54c4192817d0cb2190c13c82fd14c603e43ce89b88447066c5cc417d836a0c942f0952f07420ea44db95310b0e180c1118357086e530c21e80f9123205f43c081271512145c11e4223836a180c2c383250bc2187c6be822286af06d4a988587003e1ec41ab801300421f8c13c882486af06d43018587064a178430f84490a050d2e06083428657047c5f5881717f90c964db8d7d036109e60da952f075a54c430187b1145e176c4ce851114c609e2191c4d30b4e133a00fc01f00350a6695392ad0e3e4aaa00fc7b10b0e007c19280210cfe0a64a989512803f007c30185870bba187c32180131afa54c414c952f07520e8417383ad136e0cac0d8808913fa24b42558dcb2b2a170c2b594de803f1ec46be85872a620a64a9783a907420b9c1d58623003e0cac3f187eb0f120c8c43e93431b950cae010867f0d6e1e242e2401faa5e0eac1d083a90b0e0a64a98862306960ccc19587890fba21f4a5b93432586007c24c434baa5e0e841d4858705321ec41918fc10696))) (q (ReplayFast.packedGroup 6 0x30d492d8869026e22b419140878036021c0d68c14810f006c3898bd918060fac0d58b6d07fa0bc4089801f187e021c61b816704210bc600d81ab16da0ef460182f106be30da043c08705b6545a178cc03068a1e843898bd902760bc448988b3064729bc5d342f1803617fc3cb83b318690bbe4098c3e85ab205c620427f80a22db4165817b1805097608f825b903a30fa122c33929ed08be5d3808d175507d600d81ed03562da42ec832717fd07b65c381d999722ffa0cdcf5107a106460c08bbd179a066c0c08bbd0322044c5e681d916c2076c5e281ed177604dc4c68b7f03922ee20edc167003507665e68181177a006c0c881130592033a0c0c01b030202145e74181979a006c0c08bc5035e2d841d68bbb003606b41848b7e8303006c0c88113179a060400d8a9d007e054a0c8cbcd03222ef40ec8bc5003606bc0428b6106ce2f3a0eccbcd03222ef400d81d9023e02144078bce83b306445de801b0a9217fc3898797272606b45db8bc301ca00bc4c38b7f029a35ca0c8cbcd0322066e4098bce832306445dc819b179907261fd826883370f6400d85df103a4fbc08f8bc50e1a3c745dd8b4316fd06465e6819117760f9455641918336006c458886d2b3a06420cdcbcd06de2d845dd87a3048906460d58b7e830306b45bf4123980a03445e940a796c62f9c2138bd0814b09745b3403f8e26006c01f80a7035e048c00f82c90149048e00d803f014e06bc1ae81130272305cace886910aa03cc0b1807d175103ce1b08c04814f029c667925b17a5029e091803f003613ec1ae84d710d620d40798bd909060604089801f0592029a0c0c5fb005e132a079c123007e064400d80e509f60d7406880f30302277c089802f0c3a45920c0c01f0592084461f40f389ae03ca091c01b007e06bc27d84d717aa03cc60a403f832200fc0d840b984be30fa053cbe510262f9a052cc17189602864098c4c807f00fc00d8ca10f42021427d819109ae028408980f107de09dc05c40a189ae006c27d8421007e32843d0870d015602141ae801f14ee028458e94b701120d5430e80a50172029c62580f3187d02e661b80f31885029e1f7810d014e17ec0798a3d1805029e6268c05039a2ea2052c0fb03b60292050c421014207640798bdd17ca2f444c68bd2801f176c2ff851114ee15fc13f8433290e1234310800f0f26048a01fc01b0e6e02ac0c880e509f60d7426b803f163a52dc044861d2a22029405380f301a204ac5d340a7aade2ea2052d56f173900fe26b801b09f610842ed873307ea02ac04285ff02d600fc0cd836b0fde176405285fb090603cc12a8bd1176e0f3c561813d06aa40ec0e48859122a095a052c5d90bb60fd405585ff17e22f6c1f7825b17860f3c561813d06aa029a01fc4d7003613ec21085db0e660fd405580850bfe00fc1e78ac3027a0d5405085d7014a2fc45ed80a79bb607241928112814b175c2fd848301e613445e893af11e1028661a8bef17b202e4620403f89ae006c27d84210bb61c3438780ab194202142ff803f03e60f0c0538c3517b226ac6208bc124b60b541f7822f0fde17640c080a1014a21ac24084850752002c41a843304960bc417783230226193c0fa40a7941e029c0798bc288432db45b180f316dd0dae61a80d117b109d609b827483ef08d40fb82b68417082c92142438136090a0b2d4eb02c90b065d382c117b10a561b58294883b107421044398e16275421c42bb85760b3408f443d8cfe1aec35b808f083d10ee2c687ec887310e496d442d885a4ad221cd09707064b5221ac155237110c697d90af07064c3a210c42125fd0dc61b892bc8517047c21286d3102e0a2a212c11f084a31aa217cc2117ca0b1408f442da1020e0c95d4425903a308a210d313070642ca20fc29f14c5107620e83730712428220ed2f5072242aa037c06f0045105e20e841707220e34849441da59a423c1cd92de882f422c1b192d0872f481c1c891fe86f30de41cb4415a40648141c4905288271bcc25b41e183c24c5485a8383260110469928391217d103e1c6839b2165101e2fe94f91ea63222201d0b907ff4c141cd93288137026c2e143c1a1724c141c1931886ef0e449824341aa8251420f0c1e125ee0e2485141e1872207820f4c377078103661a081e901b10fce293880c87d3332408583e79c92043465241b983722d8208bd3b1022e4eb21d9c02f00490ea60b5877684ab175c290896904a905160b783e102890dd623484671f1d0dc68418383256d0d7627e801a864b144412b40598e4e01620c2c18501590bf600f811285bb02f40d84295852a358c1ad8d56852b0dc414a422b87ee18046ca4203818a08d472241fba2c245941ba91668123025404841e1a15a0dcc85a40c98db60782048c4ab091901fe54e801a80c70324028c1ab0035000e917839f05ba48c403d87290006416c192801b0b0a01ec16e923100c644f40288439245648a432a80332902416c19282dd246248547af867700fe10fc1d4406385ba000c03182671ebd020600d85852901018e001905b064a006c2c2807b05ba48c4040921503f64364031922b0406024491491c900660d74247860a83f701ec16e923105fa48a2040c07b05ba48c433b808121b207ec91440818006416c16e92310cee0c9400d858500f648a432a80330752182c49b848f01ce) (q (ReplayFast.packedGroup 6 0x1360268029016e49741ed823501d20474142404d8052006428b80f527a2006c2fe868f0d2215f2018d4d7015900a600d830700620e04014810707b605b4076804d015903b600d8029035605342fe8567016a0534a368eef273d00c600f801b035605340188029020e0f6c0b680ad01c3006c026c29f01ee25ba018c30706fd00a600d861d0036041c0768307035600c431e83810052014c026801b0afe10e42b1829e809b006c49681ab029a397c04387130099014e00d83810c7a014a014c01b060e00c41c0863d01da06ac01480538b0a162c08980398e1605344ea898723f100a600d830700620e0431e8029020e03b41ed8235035600e405e827b143607ba01cc41729ae00e49b440318062006a025c723023d00a600d802900631644183829506fe041c20b801b0faa0a7a014c0290062129c00d803105b200a435d858b07b6521411a94ad050500c600d81ab05b200a435d8585029a0c1c1bf810701da0f6cada892d04e60a2c070402980360c1c14a837f020e00a42c584168053006c183829506fe041c07683db046a0904143803104d656d44ac88db009600a4154883080631c2c7c782652486425c97592890062014c09f410787b605b480989ed020b0a7c00d40f980c2006a076c01b07b61f7a059c47b016503a611a932726d1031e1e6833281770fe40e54015802a000c05d89e2802b081411280148177081c10f906c814f030c14d8f48814700bc90140858986099c8a9404d8426047a01dc20b042a0c62013c1910076047a007c01b035a009c00780130036328438987a101ca01345c28b8f17020da40e68b7c809b1c4c1e58085009a04dc6038c050a6e2f4a042c17513d6275438580092256021419d8122810b2fa41848bf2809b006c65087a10e2602ac58e83550d82301c6218bdd175614a492d400f8036004c04385d705f2003c01f8a9d0226053409c80e900362a742ed80ab010e17fc1fa8ca10e261c343cb88ff28f603940a587550ea602141c98bdb17e20f3412194b7009902167be920b04861f1c20491f0801f006c2ed80ab002605d404385ff07ea3284387870d0f2e2e341c9848304aa06441e7813d001e23fca3d824b0eaa2a2c1da40278036004c0438c0f0bfe1c4c5f28c4b090602143cb839304ea009a042c0131896006c62a81ad0f2a2e5a013c1ad172d004e00d80270b1a51240d685db0026021c2eb8169170a304400f802502262fa42fc8ddb021644fc5e9886303a630149f48a0a804f009c08f80130036021c0518c0717d2041c0428c108147097c00d81ad0026301c6088b85069e21644848ca1003e1e8408989870bf24d72013c013003605d404380c70156028c05381ad0792009c6ba8b85018a02941f18c071822136c04681130b0e4432053c0a3018e004c0ba808713d6029c6038be9182202343b5852b120e218c81d40b98836021a053c0a30156031c009801b0e061b446038be907323042051c01b0bb618ac00d81ad002605d4053878701722e1400d80a30b1a06b4055803f153a0c540cd81132b5e04e4044841501f2521a05cc01b0fa63282053c01b0b1a06b40098b85007e35fa051c58d01560df43c583c91a761fb47ac91d2804f02ac1be85911406009a030c61d0045004e04385d70026018400d80850146007c089801b19421e840d68b830a960bb4085835b027621649cd8d5311522df410481a28147006c0d68b9880c3004c00f81130036021404385d707da0184ad88bfc80c3018400f8113028617e41f68013003632843d080850bfe021c2eb8175061e56c416995b317e6219c43481030bb6163429d885b12ce22b401f8521023e2ee43698fbb0eb62e7c2a0808b14de02d414b80a680c3007c08983ed09b6004c00f811300360214a548bfc8027007c089801b19421e8404283fd010e06b40128013030e2e641f6827680270fd400d8d750156047c1be81ad079a007c0898ca10f421eec1e58013171e37441b28b7c804b0df42ff878b0a7610ec010940e80270f2c3f7813b05f605a41f685f90d86136cad9886710d621a40818109020a216c4b381c111c222b49be82931f76028c3ad832f05d6517c1a9836502b61554012850f00c203b433e87c903fa237c4a8839d08d6543c1098012810f006c0438b8b01722fbc0d78c15060e2db42ff8085194231040b38c3f06fa007c19a8c0302260b3c1f685f909b656cc61b81030f1614ec05d824d0111059e00d81af182a0214620830716da203c08f8167180506be0d78b6d1806059c08f825b035e2db40b3811f01722fbc12f82d4835f021c1088b8a817306bc60a8087171602e45b682118422300a0d7c01b035e2db405cc0b9010e2e2c19d8c028173097462080b904c7021400d40b9810e2e2c60a825d1882098c61f801b003e300c08980b928c60d445ec425d987e021c5c5801b003e300c08985f9084e2db412e81af1829098e60a826306da097c5f74087803606b460a801b07f6021c08f827f1782127c16a427f810e047c1fd827f17de09a416a425d80362db412e81ab171509765b68211842231041df825d02260d840a08817023e1c4c160425d8422310400f82ee8423006c44683f917b202e408982c9003e097205cc361003656749a288c3071e2f049aa811f058a05c45f782db0171059e0b38087138d059e0438b8b00361c4c5ec8ca10f42) (ReplayFast.packedGroup 6 0x51ec3e8875501ca1d4c02780ed08e6119c03b80370b86016c04f80950172058408189eb0086194c06340b990a6216c428934501e2531c5c7861716b9016e01c830106ba03b423382ed0e3612dc02d812d0485013e03080e1017201840278f172a7d03361ae81f915024f1205ec0390d4e0d740978abf021607e412087b502ca02ac9e2405ba3da434c8f891ef00b644ca01cc03902860bec05e835d0072036404340bd86ba1d1405582ed05a102de0b78301091a0b3a01cc35d0e8a02ac389803905bd02c64ea915a8087146417b810080730bec1ae87450086042c08980ab0e1e0c040d782ed02ce09ac13780d302da01d402880bd0562062405880192a12146c018874f05a2564c01c40b180ea02f4058862502ce044c18081af0e260bb49d08fcb016e3e3c28c80ff1a860332069c35d0e8a02ac0d8835d0e8a0984137826b02ce010c085870f0e1a0c040d782ed02de0d141fd948d01a61d54385866f00bd0bee1ae874501560bb41c242f1849e088c409846e85df33144098cae85b71b0462a41f181c2090a021c35d0e8a02ac176838506ba1d14055830101da4f141fd871305b600441a2870d067a01d42da81ab033206bc17682df047a07c4021866e83e3195c78b81f103ad010e3858661042e010c06f42db86ba0b6a176c35d020e1ac400f82db8e1e226216cc7f118990b561f28fb085872ffc5b48c2318320f2c6e8428b820e0d04781802484ef04f4161420ba7ae02ca0b2c35d0e8a1ab451041338516088a064c0c904ed0476083820a80bb19cc34e940300b9041e08e8107272604cc3f0839f020e0f1a099c107023a4e4c0838133073e02240b2822c80c712f4031814c82670b6c16c82d5073e041c09982f9023a2afa16dc7d503450b66083808885ab04740dcc2f90299063e0c782d50daa06e216ac3e705f6043c1f442cf81c2170a146d0b70f96424212cc2e51b96014a016c0e5079e00b416b82350cfe0a348e2825918f20084a56428d846a0b5c1f884190f2252b418941f9827a042c07641f58dd606320dfc0ef0b2d04ce167839707360d8c8fd412982a62e62077c12301120e7c09980ef025204e40df86330c5e1ee40d141bf8252048c27840ef82520e140948123073e022407782d1045903be09180ee8267008c077c1392725034e18083f2819b2ecc0fa8813176902a6054842c8183089410c905e815302a41b9839120fd02a683e8389256500f601e841d007a0e7c1e0408d811a310a01ec03d08060e7c01e80ef081e1042027c07500c2030201ed3b1007a01d403080e901c2021c060841a807b00f409887372762005cad7813d000a03b492f855c807b04c49d895af027a1a0c9c1946128d203bc07a8187096e01fc23083bb007a0e4421a9208807b02a403f83bb009e40f483b9057209219ec1a3803d068a041439c9087051a37b406980cd19cd04c613c86ba81df03bc850930b28c2480409980ef261656bc09881bf01ea1aec08e9304837f03bc98593b12b5e04c485092ff096e0ddc09c83ba826303bc850930b2b5e4ec400b940f25fe0ddc92f8130826705548d74131800a03842ae40efa1420d8c34983ff073e4bfa069c0d3026204cc07740d3837e1e943888883109a07e409b80d284bb46b484e815523f9066e12e819b065205f2169d1950e5246620facc21184607d45f542cfa0a241341c6905480a7014c96042c98726021a041c13d0212020a163c02f261d0b160448431058a42741b990a6858b10c41c4839125e10a1635d89f9050a2902160c0bf018a025412a42b5827a03b201ac03516b90ace1ca811e82e701840b993668547021c08f84dd182d0a7e0cc8297823e205c21242958cd24e2a12ec51104b90a4e5da8bb30517204c5d1428780c203b2142c665011e1f9a012d50129c9006e012801a84ff10f400d427b883e006a13bd387003508ae115801a84eb0f5c00d418b8316006a132c31b00350976a43801a84b7229c00d4255a8e6006a128c7710035093641f801a80db01b400d424b928e006a120c2c7003508ee1ab801a847314ec00d4215878a006a109c23900350846446801a841f083c00d40218042006a105c99100350826159801a840f0c2c00d42058546006a0fec49f003507be321801a839b1f7c00d41cb9f32006a0e0c2c9003506be3cb801a835b27f400d41ab8cb2006a0d1cca10035066e310801a83332c2c00d418dab72006a06bc0d70035061e19b801a830b110c00d4167a6aa006a0a1d435003504fe9c7801a827b17f400d41398afe006a094c58d0035048e2c5801a823b161c00d410b8b0a006a084c5db0035041e2c8801a81ef180400d40f589f6006a076c61f003503a630d801a81c3186400d40758bc2006a038c5df003501862ee801a80a74adc1cd9082809b184c00d4031856a006a014c01b0bc206ac1ed8307005201340188fcb00a656d400d93d106fe05340c2861d047500c6018805387b605b4070403180360c1c014829506fe019c038807507b606acada80310332187472f80530b220e241b9908a80a7006c014806700e20c1c1bf83db035656d4018861d00ea0634011825100a5013600d8029060e0f6c0d585e1009a56d422a88dd29f20184038837f006216142c3861d0319018600d94f9016e145c9e884070d0a0182026c01b00520134006807500e22564094857f1911)))) (q (q (ReplayFast.packedGroup 6 0x66c19c80ac801b00642068039001a0d0a01cc019012e54f401c853901ae014ca34840505f201b40fb80e50256088c08f8279101e093a029c097003254f401c946903c654343178307275a566c25b839f2aee014a00cc097007254f404d80a100320b441cf8416803300e404b809b272651a4a9e8f491e1a085c04a803f05d2085c01f80bb04f60fe411e801906850286a34953d1e9201840838217007e0ba4136826b0976122405092590fd5028608389a6813709e41c24097807251a413c8097070a20aa04bc097013311840d14097807251a40449526812b085c01f82e70576014a01cd5af0d0604f404a8667007200fc09840958d72020c35b4039812a234401c9506812b0544a34956f020e11840d183850029024e92c84610569024608f83a71ebe14c439684e2811b539c10b4003811a089c001821f04424212046c08d20ba000c114923e811b0234849821d20f5023610d91548107041c0c3402da83e00b4acd4081a01e1cbc39590b080bb042402e40798d060c0400883fb28c24e0c0d34077807e0df44c782e30412140c3578ee080d301a403ac0750e4a1cac9084075a3d21c748f340698602014403a803f01261c1c43e86c51266084c1ed85671436024401494d7057e0ec2012c30700262d7a005c077010201a403c87bb007e1c4c00581a304c6118417c80238112039402780230446009454481e10fee00f2040cc17010602040088069007e06c41a2870d08c2023458381670826052c3328d6500450236050807881030204041807902ce1c4c5b78c17010e2f0c4e88bda810702040b3805100f21c4c0e08bdb182e2e345e18113057a0de2040c0790142305a03bc0ef00d3004403c8077027a061c01f807f01da01d412582c500d2085c9d8946106720974046808680d31eec0348949022d01e6625801f05da041c03bc03f036a0b12031c33900c5017607780ec809f013c02e915f0706458a02ec38907224572027d037206a0dcc81940438a0600fe07a835d281e0e7c1ae804300f202cc4ef839f008601e4059803f01d2013a021c73b00ba010c1cf80b306ba03d4a07405d88ca00fc119805c809f0d1401f816f009e15ba02ec35d073e014ca348077007e1c6c83990b7213a55dc32a8081033e26cc82990bd0f820172040d0b720e619dcabb871b2072121c07389370d3a1eec1c2828c80ef0be401f404f81ea0d741a18017802e497a01fc713009e00fc03b8307170d01de01f83fd171a0d740378b97139e2e34027835d02ce053c0e094fd0226277c0a68987039d01be083801f04f2044c0a689870145013e01f81b101ea2d74027806f001e088a037c0f5010e2d742eb8b8d0906135c0b38185053a1bd4ab54063a73a09da027c04f01ca03d40d8803f16ba018c14e8167001e2e62031c35d01ea0e7c1a590c880b704e4041404f81ca0d741cf873703f5010e1ae80888073041c0c6403782aa0b4a008c2ed001600441c38011006e1c4c39a8731007252dc053403980721c4c00882ed00160c040d7804303160c44089404381ca18f438580b10266093a01cc0370e621cd41fd834500a205bc008800b060206bc1ae803927ae03f4a368043055e1bb437883e103e211d2021c301068a00e49eb80370e621c341fd835d067a12f40d48022807300dc398870f0e1a0fec1a2801100160c04389835d034e00e402f833d0ea6189c03780e11182026201cc3fb068a014438983010dda1bc404b81448023010c18081af006e0bb401c8147068a1e84398870f0022042c18e83fb00a205bc005871306ba23fc3dc942b05ea1d4c03085c302e6044c0ae8023076e01e446080e303ae04bc168804f05b62de2027c16310a224241618813009e17dc9ae8c56809f0bbc6ec8ed680870c0401b82ed00720d14387870d0022042c1fd816f0dee0f540e283f30ea608dc05b40398022042c005803705da00e402d804f008634c4a86811b0359016e08987130dee0b7c6a2814d05a20e144c391e080870044085800b006e0c040d782ed009e010c38780c880873cbc2bd8a130f72010a027c10b02261c4c072800b05da059c0a682d1070a261c1789132808700c41c2959280230d7401b801100861b9438787311131010e180835d01da01d401cc00b036100460d5835d033200dc5098301035e0bb42bd80ed00ea002c38993c507f61cc4a1588990cd6004410b865f070a0cc2005c037060206bc38982ed06ba098c0d183070e1e1cc414a82f901ca002c0d58899019a1bc401c8223001e03ec0658b5c807303140578fd52191002e0558039079a1c3c38680370da2002c0d183f50e260c04176810b01c20fcc3dc83af0ea6026c12186f7047d00e61838301035e27ac18081af060e002438982f9006e0bb40d18263052a1cc405583fd06ba1c6c4ea80e52386466c89591bb098246d42b091c10102464201bc71300720c0435681af05da00dc028834507f61c340a58a67067a06ec17c838505a2013c0d393e11aa20494021404f897a018c021d55f094100de18080390d5a06bc38982ed019a044c0a6803706aa0b44055826303462c743e880e50a7e03ac12789d5227100de18080390d5a03340a682ed06ba02f401b838523ee47c40d8807501da11cc8f6904b00b21ce48f04037817a0c0401c86ad019a053408987131f3606bc176835d01560fd413181a3060e) (q (ReplayFast.packedGroup 6 0x41c3f5803724b2000a01bc107060e0be43f58089006e02b40318569016500de2b880b2806b041c01b803d219e00d48838159204d00f60ab9106806f041c86a40359e9e0c0411c8089202611c454b902a804714f410385132055002e389800a802f303c09b8b9680230ab42208f9e801700d401887bb007e002c00b8011068a0224011805f0ac60e141164035807e002c07b805d002e014400880890046041c6108b79176631541de81e88047004401f821700f20b1200bc2f90015003e01e8b868017002c79393c5007e0c0400880ed020e017c007855d0686005c00593c5007e004418080ed020e017c38782d1070a06c40e08089082e00dc149400f85a20e140088089007e08b2005c03f0602004413181a3001601840418187012603bc011400b8022002c01f82c9001e044c4ef805f058d003e005801105920224131830701ca00fc03f80410446003c01a4041a06e457c03e822e807b03445ea403b84f200ec083800c807700f401d87d7037900f600f81130112041c028814d130e414c03e806f175100ee3eb81a280731b5c16581b2806f000431986b8802b1eec00a811e806300c41bd836913ba098c6b4880f1ad900ce10881b080630d544ee80ab163a14fa016d13722ae055c8944027a406414c1c191fc803b1c7408f40038006003604480b280070e7c02f81928003000c048800300020034059827f000606aa00cc30d0031000e000800d01f2041ca568001001a000c01f8033006202ac05480ef05160784ac6830705f2009c083803d096e095400e87f7005a122c202804f044618dcacd80bf008e2754a90894c8067000c018803f004e041c000800d0e7205dc01e80a9070a0076116801d0182086403d837320c1000e08386bb0006041c01c86ba804f009c333810709e200c601f8048804f199c08386bb0d6a1a040d18003870a000a00ec21b044a01ec02c92368007000c17382e9061a0004006847702160aa4153801d1f1e08ec47f8030803b09ac10a81d480070b4401b8003004e047c1668c21023e0a4400ac80f0849000e18692a7001a4a94000907b091e11dc085800303aa4a8c327866711fe00cc1d1801525622334042867927f20352001d07b00ae4a9c0018f49255612d40428299003900de0008a63296e256c7a44001800200440444001806e01840e58041000200ec02a8107006e047c107820c808300040448055009a00dc17382e3081a010425b8215034901061718053006e010413988dd112e012c528405f820e06fa02ac08908e60242024c2ed0d4e1ab402f403b8076042c044403b827a00dc1434001806e018404481f9007603dc1fb80730556000201dc001054e01241f8800105ae02ac01b8055011201b423980ef020e019c04084b704b628542dc848904c60a842058ff507e6275401d4049800201243898096809300040448055006e12dc12d85b9036201240008c95006e01b4077810700ce08d437586ff04e200a4a80959307e501560008089006e0254046809900aa096a04cc1ff0319025e16e82e8811b000404482d700aa023204ac00d006e10a2033c06701120246180824c80cf00042068066811b04fc040c3071fa501b62e08b1704a9019e0838384803301840fc4001806e00340008019011211d40838039821651ec0d140018112003401b801908ea042c083848f007212dc8e394e704560bcc1c282d100ce4aac95192a522a64a9c14c84c30001019e0898987034100e60068019006e022423a8107070a00e400c80c30cd6075201cc089001a00dc00c847501de041c030806704ce00e41c3863d00da02041d286a1036e1bbc37e86f9004e2754957408180c202240068037003211d4033806d0216539c12d85b91f9606c4039c51f034d01b61d083f71f9606c201cc06729d213bc1c283310a8e19a435081eb2a8d006600c8037861a022200cc1d50112198c52d847304990036006803900da01cc00c813f0b7202041268691061a041c234803706e902060068039028601b40398019061a1bac046809108d20dd404080948123015409f408d861a01840fc948080e71a0c09f8143091226eca4f406d8022003201cc00d00220034186801900da01cc01c808d05d2025c08594810121025e006830d00e6023410b409585d20242046c30d08d2010406f4039913a00340398011003200e4186810b29023e3c040c40d012100e6039803880bf018402f859b0d6901ce0068683061a0184039805f26761b8c0f786b480e7119c1868663031901b6006830d00da1a0c23381f480db227400c800d061a085c085948100223e3c0838037a8fa024200cc689001a0c3403980950032017c3358143011a041c234810b272a50bc0369481006e270c1c240378cd6050c18682f3020e52d4190959b060e004401382e9023e01d401b808080db00341868095003201cc02f866b02860234085939500da041cacd8307070901b6186807300a601b438c408d85fe0232039c06100e5025618680610d06199c02f807389124cec698825a80ab16e4126401980aa006401cc0390019006600c800d08d2042ca408f4900a6012600882e880330034186804908d2042ca408f4900a609d42dc8307003219ac0d24019861a00640a1405384da09ac0a1404980aa00e6186821680330124160400d8032025ca9e800d27260d0c0398099060e) (ReplayFast.packedGroup 6 0x13345c740278016005c001892904be0004043811f16ca2ee435f8bf08007002c001800918aa005c1fe93ef17f6009c5cb802b07be07345f2842f02e2303a015c003004e00bc62540278016005c001800918aa4fbc0008087023e00947e8819116f20b2c36b827d036500260048027005653d2017c0170006006401683dd039900ae00b800307be0734016825f005500b60058001010e047c5cb84cd17c900ae00b84370eb6000404384830b9e041c00f8113029a17dc4c38f831efe108c3f8810f1705009e004801700062e34625825f003e2fc406d81128013002c28e80170002021c08f8fd107f607240fe834500d600243d0802701e62dbc01c8bc2804f000c00c810705fa000406280870a1a17dc7b08f65219e0a9405281f3116610aa00cc00b0002021c08f8b790d7e064200bc00b023e205c180800b000631ac00b8c570472007c608811307ca0d8409d801916f601445cc86c310d24d1445688c3004e094c5f384010716124c5da402780160ff400f810700a20534089813b06c2000408f810504121e8402186af28be01a41c582b90281006600583fd000631ac608801f022604ec1b083e5002e315c7938001010e047c0ba83bd0bae233c0d88bcf068a1e84326832b0f160f5400c817f0206099200cc00b07ca216442d88a9118a0d3420082eb12de094a00bc00b0006047c00b881718d6007c60880350225005e00b800b0756047a00bc017000600040438c6b020e007c0288c11022605345cc813b1f060b62008c30107ba144409c807111de00b431d8126801f01445c740038016033a000c00b00020ff40078003061a07bc14f40038016022400c801f001e1aec059800b0112000c00c801f001e004435d800107fa09641fc87172706075c0d88211052d0066044939300020ff40078003016656bc013802e8023000c007800107fa00441568019005600be082800b1b960b941b8402b804e02ca00ccd07002302249ab800b003e003c35d80b28007002c00083fd0522004400c802f003e00440018011005500be005800107fa0a4414b401984f20a5a00bc00b03cd0046180824d001f002c0008107001e00440e482911fa2047c0c882cb103a2de45fd817b181d00460058001020e0ff414b400f8016000408f881d0016000408383fd023e0a5c1488191059600dc1fc8032801b002c0a94001801e00040058301023e098c17c800d003209340918113101e2e646088b4318ad003600580050d760be40d1800d00224f5c80180b28023002c08f82f906b2001435d8263101e2e6460881372419003602f800b023e0be40d187a1060e098c09c880f00622e646088c5716f60fb409b800c80030be41808005060e2de41318c6b181e2e5c00b8c4b000217ec12686e102463152000c00503461e845cb83ed189617ec26f886b10d220d49be803d02261ed40008bb2801f00440078c2103de01bc60b400f8016003c0898bff00222e1c5a18cb918322fac9f7801480232ffc007811302760fec01f8c21020e07bc01d805100220d1460b8b690f42028c01783b31a0e4b64853890b06b6056c42d8beb1e8e097c611403f80160fec5ff800f022604ec1b487a3002a09a47e88beb032a2da2007c019001e002c00f8c21027200fa007c01f184201041fc83fb001d0106005811f06b20b4435d92e3002a09a41c0400f8016047c6108359182e039400786bb22cd00fe60c8121002900f600582b3005e0c5c2ad403783222e5c5f286291895001e0b48006806b0ef41af402d82720c12015c00b04fd009e005802a804b01c44f8401d8212555200dc00b05cd004e08387ec800f0444003400d821a4ed2002c2f90602007c0838005007609341be83070226004c0128b5d16ce2d9457b81a2800b010400f8301020e00341268035003a0be40728239007e512408481a31e860fd43d581c7034a008400d86cd0fda021c55f8027023e088c03a86d3081600140e1954e804f0c04084802d1e6a14d4aa7400d834600dc01381070f9e49640064037803a009c3c58107060e144402d827702fa02b2013c01f020e1f9c17c811324b2022424a802f0606009a01ac01d020e074200ec107007a1fac183801d067253a4059868d003e4e5200ec107007a1fac0238107007a1fb400e8789006e012c02482ed10490076180801d020e00dc12683071e2e012c024803d277e0bb451d83cd026a151c17181a5050500761808107007a1fb4336804503ca00dc12684ef00ca012404381e327560c1c78b93bf05da00d44c783f5034a20b4002849d003a3fc2025c301020e00dc126804b05da01243e18707060e031404380e90835012e1808107006e09343e180ed00ee0c04083803705da093402487c30e0e00f43f583071476011c02690130fd2012a026c005031e3d8a025c62f05f23c64100804b0542260a025c3f1277a0ada024c301020e00f49df87eb0fda00dc12682ed060e06141e9825f0f02011c8098f1705361fa4024804b0e0a1b241408301020e00dc126803d0fd64efc0239013060e3c5c0c2825f05361fa4024804b05da30ac17180c30049012e18083d300e208143d9851b04ae29e2024c10704be0c1c93081de808f082c056403d804200de0838307006e002c01e824506720be49ce82850056044c4b0811501ba0e0c24a403d807a010600f81b8807b041c04480ac806f))) (q (ReplayFast.packedGroup 5 0x30640038113002252c40ed4007800e000c5b48009004a003c5de400980062e1c001812118324fbc0ec8bea800f000c0908c1927de2fac7e881ec800b000c002801f17fe044c00480131846001c0288b870bf24fac433886f11ca305c00585f902d6000404385d5023e1b4c00184cd1416365c5ea850d013e00a44208c1880270c04004800500060004043811d0692081401284d7182e2f543d78249170d001e005800500062da40008087023e308c36980071832004c1cc8bea8027002c002800300262f5400f81130002021c08f8017170e2adc19f40178016001c001800517fe004c5ea83eb16d2308c1e58001010e047c36987ef0012007ca5b800b06020d1434383fb02de044c0018c190a1a2f5400080870bae05a41518c1710f224cc12384830bee0a940a486cb05d622fc14783b101d24a52003c30100160014001801317aa308c5b48009003e044c0008239000e2fac00b816f07f60d143438213008624cc0108a9700360c4a00bc00b000a000c0008087023e28745c340078016000c5ff83eb07961fbc00080870bae047c00b8b87156e05e42fc809d2b66219c434823112ce22b40038fba802f18b41a2401380160c040008087023e00140018c230da62da4004801f0226041c1fc8105041208d460b808f002e027c00982e103ba0f545f5801d1832042411c81d30086008c059401d8fde175c0b4819d032d004e00581050412023c0028003182e002411a83f918460f2c0008087023e1b4c3f785d702d2007c0898107054e2e8c0458027292a09c43358013076a0d54175801d1832067414488e312ca2fac2f28fbb29b6148c196401d803a150ca6d80b4804f0414104808f000a000c60b8009003e044c0158c1903a6009a015c00b0002021c08f86d30fde175c0b48005000606744b287592b2e2faa013c1050412023c009800513fe0dfa00bc00b003e044c0028003182e17dc000808709060a8c1e5811f0da61fbc2eb8169020e365ca3f88ed0a1614344318c190306074c0818250801300140018bbd00122da4007c00b00060004043811f0d7e305a004c00b00020024a5887068013002c00f800100a2053400180050232021c08f8bbd0dae041c90740038016047c00b8003001224a400782cd05962e6a007c001001e000c00b80092a72009c04385d70a96216c462836d1b9a0edc91c86d112520b540d98bba801f002c001801700120c7c08983fd2a7206c40138929023e2d841a282cb12fe2d9a004c00b0002005c001825f00122fcc1b683b9010e047c00f8c0702260f940158bc502be233c0a0800f16e100ae0058003002e00240008087023e0d240128c4317ba) (q (ReplayFast.packedGroup 2 0xf34003830704c60fd40028001010e047c00884cd001a2dec5f386bf0302002616b800905c100460058003000e098c094400f800e000c00780070006068c3d08005172e2fec2fd8551181d003e1838263001a2dec5fe8b9906763042004c8490405001e17c8003801600140018c21002a002c00180010242) (ReplayFast.packedGroup 1 0xb000a00040018263023e203c6264005800a312c000c00b00060c1c13183f5000a0004003800f079a00340168009003100360058003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39266 : (runProg 6 (evenMask 217) (s39266,get4 s39266 0) p39266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h64 h72 h76 h80 h84 h91 h98 h103 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3205 u125 125) u128 128),Z6582,(R u1 Z3 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4167,(R Z7357 u98 98),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1627 u16 16),(R (R (R Z4839 u8 8) u72 72) u91 91),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2412 109),Z5552,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3501,Z6821,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1145,Z4378,Z7580,Z1145⟩,⟨Z1871,(R Z5081 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z5715,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3710,Z6979,Z455⟩,⟨Z1321,Z4595,(R Z7745 u98 98),Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5248 u91 91),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2781,Z5986,Z2781,Z2781⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z3986 u8 8) u72 72) u84 84),Z7206,(R Z695 u16 16)⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z4770 u8 8) u72 72),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨Z2270,(R Z5386 u84 84),Z2270,Z2270⟩,⟨Z2983,(R Z6266 u44 44),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3284 64),Z6682,(R u65 Z29 65)⟩,⟨Z1004,Z4211,Z7495,Z1004⟩,⟨Z1727,(R (R Z4856 u8 8) u72 72),Z1727,Z1727⟩,⟨(R u49 Z2490 49),Z5599,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z255,Z3564,(R Z6843 u98 98),Z255⟩,⟨(R u119 Z1178 119),Z4427,Z7625,(R u119 Z1178 119)⟩,⟨Z1946,Z5120,Z1946,Z1946⟩,⟨Z2652,Z5754,Z2652,Z2652⟩⟩,⟨⟨Z505,Z3756,(R Z7017 u44 44),Z505⟩,⟨Z1347,(R Z4639 u103 103),(R Z7798 u44 44),Z1347⟩,⟨Z2154,Z5273,Z2154,Z2154⟩,⟨Z2853,(R Z6062 u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4007 u8 8) u72 72),(R Z7241 u44 44),(R u80 Z756 80)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z4787 u8 8) u72 72) u84 84) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R Z5423 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R Z6374 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R Z6754 u98 98),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4266 u84 84) u91 91),Z7517,Z1095⟩,⟨(R Z1813 u103 103),(R (R Z4874 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),(R Z5629 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3613,Z6876,(R Z295 u72 72)⟩,⟨Z1206,(R Z4494 u91 91),(R Z7667 u44 44),Z1206⟩,⟨Z1981,(R Z5168 u103 103),Z1981,Z1981⟩,⟨(R u49 Z2687 49),(R Z5793 u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z528,Z3806,(R Z7085 u98 98),Z528⟩,⟨Z1370,Z4695,Z1370,Z1370⟩,⟨Z2185,Z5310,Z2185,Z2185⟩,⟨Z2882,(R Z6130 u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4027 u8 8) u72 72),(R Z7275 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R Z5465 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3057 64),Z6450,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z6797,(R u1 Z104 1)⟩,⟨Z1124,Z4336,Z7543,Z1124⟩,⟨Z1849,(R (R Z4894 u8 8) u72 72),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R (R Z5672 u91 91) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3656,Z6951,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1249 u84 84),Z4534,Z7707,(R Z1249 u84 84)⟩,⟨Z2036,Z5219,Z2036,Z2036⟩,⟨Z2762,Z5863,Z2762,Z2762⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3866,(R (R Z7130 u44 44) u98 98),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),(R (R Z4753 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2220,(R Z5350 u84 84),Z2220,Z2220⟩,⟨Z2957,(R Z6205 u44 44),Z2957,Z2957⟩⟩,⟨⟨(R Z931 u84 84),Z4123,Z7332,(R Z931 u84 84)⟩,⟨Z1552,(R (R Z4821 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u109 Z2359 109),Z5512,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3098,Z6510,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3209 u125 125),Z6606,(R u1 Z12 1)⟩,⟨Z992,Z4178,Z7372,Z992⟩,⟨(R u80 Z1644 80),(R (R (R Z4843 u8 8) u72 72) u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,(R Z5559 u103 103),Z2435,Z2435⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3528,Z6826,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1149,(R Z4392 u103 103),Z7585,Z1149⟩,⟨(R u109 Z1905 109),Z5092,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z5721,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u12 Z470 12),Z3716,Z6986,(R u12 Z470 12)⟩,⟨Z1328,Z4607,(R (R Z7752 u44 44) u98 98),Z1328⟩,⟨(R Z2082 u72 72),(R Z5254 u91 91),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2785,(R Z6002 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z3992 u8 8) u72 72),Z7210,(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),(R (R Z4774 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2276,(R (R Z5393 u84 84) u103 103),Z2276,Z2276⟩,⟨Z2987,Z6282,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,Z6725,(R u65 Z34 65)⟩,⟨Z1008,Z4230,(R Z7502 u98 98),Z1008⟩,⟨Z1736,(R (R Z4861 u8 8) u72 72),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z5606,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3572,Z6850,(R Z268 u8 8)⟩,⟨(R u119 Z1183 119),Z4442,(R Z7636 u44 44),(R u119 Z1183 119)⟩,⟨Z1953,(R Z5135 u91 91),Z1953,Z1953⟩,⟨Z2662,(R Z5761 u103 103),Z2662,Z2662⟩⟩,⟨⟨(R Z509 u76 76),Z3761,(R Z7046 u44 44),(R Z509 u76 76)⟩,⟨Z1353,Z4655,(R Z7818 u44 44),Z1353⟩,⟨(R Z2159 u44 44),Z5279,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z2857 64),Z6078,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4012 u8 8) u72 72),(R Z7248 u98 98),(R u80 Z806 80)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),Z5434,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3023,Z6394,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,Z6759,(R u65 Z67 65)⟩,⟨Z1107,(R Z4294 u84 84),(R (R Z7524 u44 44) u98 98),Z1107⟩,⟨Z1818,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z5636,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3619,(R Z6894 u44 44),(R Z299 u72 72)⟩,⟨Z1214,(R Z4503 u91 91),Z7680,Z1214⟩,⟨Z1995,Z5176,Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z5799,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3830,Z7089,(R (R Z559 u76 76) u91 91)⟩,⟨Z1381,Z4703,Z1381,Z1381⟩,⟨Z2189,(R Z5318 u84 84),Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6146,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4031 u8 8) u72 72),Z7308,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z4808 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z5471,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,Z6462,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z6801,(R u65 Z118 65)⟩,⟨Z1132,Z4350,(R Z7549 u44 44),Z1132⟩,⟨Z1853,(R (R Z4899 u8 8) u72 72),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R (R Z5680 u91 91) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3675,Z6956,(R Z352 u103 103)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4540,Z7718,(R (R Z1253 u72 72) u84 84)⟩,⟨Z2044,Z5224,Z2044,Z2044⟩,⟨Z2769,Z5879,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3875,(R Z7155 u44 44),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1423 12),(R (R Z4757 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2229,(R (R Z5359 u84 84) u91 91),Z2229,Z2229⟩,⟨Z2964,Z6214,Z2964,Z2964⟩⟩,⟨⟨Z941,Z4134,Z7338,Z941⟩,⟨(R u29 Z1556 29),(R (R (R Z4826 u8 8) u72 72) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),(R Z5522 u91 91),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3102,(R Z6534 u98 98),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3276 64),(R Z6630 u44 44),(R u65 Z21 65)⟩,⟨Z996,(R Z4190 u84 84),Z7383,Z996⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4847 u8 8) u72 72) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,Z5581,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z221 65),Z3538,(R Z6832 u44 44),(R u65 Z221 65)⟩,⟨Z1165,Z4403,(R Z7605 u44 44),Z1165⟩,⟨Z1925,(R Z5103 u91 91),Z1925,Z1925⟩,⟨(R u113 Z2617 113),(R Z5729 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z476,Z3722,(R Z6996 u98 98),Z476⟩,⟨Z1333,Z4615,Z7770,Z1333⟩,⟨(R u109 Z2110 109),Z5259,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u119 Z2820 119),Z6022,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z724,(R (R Z3998 u8 8) u72 72),Z7224,Z724⟩,⟨(R u29 Z1473 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2285,(R Z5403 u84 84),Z2285,Z2285⟩,⟨Z2991,Z6358,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z6737,(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4239,Z7506,(R u29 Z1056 29)⟩,⟨Z1782,(R (R Z4865 u8 8) u72 72),Z1782,Z1782⟩,⟨(R u113 Z2507 113),Z5612,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3578,Z6857,Z281⟩,⟨(R u119 Z1192 119),Z4459,Z7641,(R u119 Z1192 119)⟩,⟨Z1966,Z5141,Z1966,Z1966⟩,⟨Z2671,Z5770,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z513 12),Z3765,Z7056,(R u12 Z513 12)⟩,⟨Z1357,Z4666,(R Z7825 u44 44),Z1357⟩,⟨Z2165,(R Z5286 u103 103),Z2165,Z2165⟩,⟨(R u119 Z2867 119),Z6094,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4016 u8 8) u72 72),Z7257,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3031 127),(R Z6410 u98 98),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,Z6771,(R u1 Z89 1)⟩,⟨Z1114,(R Z4306 u84 84),(R Z7532 u44 44),Z1114⟩,⟨Z1824,(R (R Z4884 u8 8) u72 72),Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R (R Z5655 u91 91) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z320,Z3635,Z6918,Z320⟩,⟨Z1223,Z4518,(R Z7691 u98 98),Z1223⟩,⟨(R Z2001 u55 55),(R Z5204 u84 84),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2734,Z5814,Z2734,Z2734⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z3849,Z7101,(R (R Z563 u76 76) u91 91)⟩,⟨Z1385,Z4714,Z1385,Z1385⟩,⟨(R Z2210 u44 44),(R (R Z5328 u84 84) u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2928 113),Z6170,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z905,(R (R Z4036 u8 8) u72 72),Z7312,Z905⟩,⟨(R u93 Z1529 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),Z5477,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3081,Z6482,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z6810,(R u65 Z128 65)⟩,⟨Z1136,Z4358,Z7567,Z1136⟩,⟨Z1863,Z5060,Z1863,Z1863⟩,⟨Z2575,(R Z5691 u91 91),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z415 1),Z3682,(R Z6964 u44 44),(R u1 Z415 1)⟩,⟨(R u29 Z1261 29),Z4546,(R (R Z7734 u44 44) u98 98),(R u29 Z1261 29)⟩,⟨(R Z2053 u8 8),Z5233,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2773,Z5947,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3889,Z7176,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1427 12),(R (R Z4761 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2235,(R Z5369 u84 84),Z2235,Z2235⟩,⟨Z2970,Z6241,Z2970,Z2970⟩⟩,⟨⟨Z954,(R Z4142 u91 91),Z7345,Z954⟩,⟨(R u93 Z1581 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z5527 u91 91),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6546 u98 98),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3280 64),Z6662,(R u65 Z25 65)⟩,⟨Z1000,Z4202,(R Z7491 u98 98),Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4852 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2474 80),(R Z5594 u91 91),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,(R Z6839 u98 98),(R u65 Z233 65)⟩,⟨(R Z1172 u55 55),Z4415,(R Z7613 u44 44),(R Z1172 u55 55)⟩,⟨Z1937,Z5112,Z1937,Z1937⟩,⟨Z2648,Z5745,Z2648,Z2648⟩⟩,⟨⟨Z495,Z3737,Z7004,Z495⟩,⟨Z1342,(R Z4626 u103 103),(R Z7777 u44 44),Z1342⟩,⟨(R u109 Z2128 109),Z5266,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u119 (R Z2836 u103 103) 119),Z6046,(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4002 u8 8) u72 72) u91 91),Z7232,(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4782 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u76 76),(R Z5412 u84 84),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2995,Z6367,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R Z6741 u44 44),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z4254 u84 84),Z7513,(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z4870 u8 8) u72 72),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z5618,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3593,(R Z6864 u44 44),Z291⟩,⟨Z1201,(R (R Z4483 u91 91) u103 103),(R Z7647 u98 98),Z1201⟩,⟨Z1974,Z5153,Z1974,Z1974⟩,⟨(R Z2678 u84 84),Z5784,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u12 Z519 12),Z3794,Z7065,(R u12 Z519 12)⟩,⟨Z1363,Z4679,Z1363,Z1363⟩,⟨Z2175,Z5295,Z2175,Z2175⟩,⟨(R u119 Z2873 119),Z6114,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4022 u8 8) u72 72),Z7267,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5457,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3049 u91 91),Z6426,(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z6793,(R u1 Z100 1)⟩,⟨Z1119,Z4318,Z7537,Z1119⟩,⟨Z1831,(R (R Z4889 u8 8) u72 72),Z1831,Z1831⟩,⟨(R u49 Z2528 49),(R Z5663 u91 91),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3644,Z6947,(R Z325 u8 8)⟩,⟨Z1231,Z4526,(R Z7698 u44 44),Z1231⟩,⟨Z2031,Z5211,Z2031,Z2031⟩,⟨Z2754,(R Z5823 u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z573 12),Z3857,Z7122,(R u12 Z573 12)⟩,⟨Z1415,Z4723,Z1415,Z1415⟩,⟨(R Z2214 u44 44),(R Z5343 u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2942 u125 125),Z6190,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z926,(R (R Z4042 u8 8) u72 72),Z7320,Z926⟩,⟨(R u93 Z1533 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),Z5489,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3088,Z6501,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z6815,Z141⟩,⟨Z1140,Z4370,Z7572,Z1140⟩,⟨(R Z1867 u98 98),(R Z5073 u84 84),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2589 49),Z5708,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3690,(R Z6972 u98 98),(R u65 Z441 65)⟩,⟨(R Z1304 u91 91),(R Z4559 u103 103),(R Z7739 u98 98),(R Z1304 u91 91)⟩,⟨Z2068,Z5243,Z2068,Z2068⟩,⟨Z2777,Z5966,Z2777,Z2777⟩⟩,⟨⟨Z689,(R (R Z3980 u8 8) u72 72),Z7183,Z689⟩,⟨(R u12 Z1432 12),(R (R Z4765 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2239,(R Z5378 u84 84),Z2239,Z2239⟩,⟨Z2976,(R Z6254 u98 98),Z2976,Z2976⟩⟩,⟨⟨Z962,Z4155,Z7350,Z962⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4834 u8 8) u72 72),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z5538,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3170 64),Z6570,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3206 u125 125) u128 128),Z6590,(R u1 Z5 1)⟩,⟨(R Z988 u91 91),Z4171,(R Z7363 u44 44),(R Z988 u91 91)⟩,⟨Z1637,(R (R (R Z4840 u8 8) u72 72) u91 91),Z1637,Z1637⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5555,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3505,(R Z6822 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨Z1146,Z4379,(R Z7581 u44 44),Z1146⟩,⟨(R u45 Z1873 45),(R Z5084 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),(R Z5717 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3712,(R Z6982 u98 98),Z459⟩,⟨Z1322,Z4599,(R (R Z7748 u44 44) u98 98),Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5249 u91 91),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2782,(R Z5990 u98 98),Z2782,Z2782⟩⟩,⟨⟨Z696,(R (R (R Z3988 u8 8) u72 72) u84 84),Z7207,Z696⟩,⟨(R (R (R Z1463 u76 76) u84 84) u91 91),(R (R Z4771 u8 8) u72 72),(R (R (R Z1463 u76 76) u84 84) u91 91),(R (R (R Z1463 u76 76) u84 84) u91 91)⟩,⟨Z2271,(R Z5387 u84 84),Z2271,Z2271⟩,⟨Z2984,(R Z6267 u44 44),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R Z3286 u63 63) 64),Z6683,(R u65 Z30 65)⟩,⟨Z1005,Z4219,Z7496,Z1005⟩,⟨Z1733,(R (R Z4857 u8 8) u72 72),Z1733,Z1733⟩,⟨(R u49 Z2492 49),Z5601,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z256,Z3566,(R Z6845 u98 98),Z256⟩,⟨Z1179,Z4430,(R Z7633 u98 98),Z1179⟩,⟨Z1947,Z5124,Z1947,Z1947⟩,⟨Z2653,Z5757,Z2653,Z2653⟩⟩,⟨⟨(R Z506 u76 76),Z3758,Z7022,(R Z506 u76 76)⟩,⟨Z1348,(R Z4642 u103 103),(R Z7800 u44 44),Z1348⟩,⟨Z2156,Z5275,Z2156,Z2156⟩,⟨(R u64 Z2854 64),Z6066,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4008 u8 8) u72 72),Z7243,(R u80 Z758 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),(R Z5431 u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3009,Z6378,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z6755,(R u65 Z63 65)⟩,⟨Z1096,(R Z4270 u84 84),Z7519,Z1096⟩,⟨(R Z1814 u103 103),(R (R (R Z4876 u8 8) u72 72) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),(R Z5630 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3614,Z6887,(R Z296 u72 72)⟩,⟨Z1208,(R Z4495 u91 91),(R Z7668 u44 44),Z1208⟩,⟨Z1984,(R Z5169 u103 103),Z1984,Z1984⟩,⟨(R Z2705 u55 55),(R Z5794 u103 103),(R Z2705 u55 55),(R Z2705 u55 55)⟩⟩,⟨⟨Z531,Z3811,Z7086,Z531⟩,⟨Z1374,Z4698,Z1374,Z1374⟩,⟨(R Z2186 u98 98),(R Z5313 u84 84),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2885,Z6134,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4028 u8 8) u72 72),Z7280,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5467,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3061,Z6451,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z6798,(R u65 Z115 65)⟩,⟨Z1125,(R Z4338 u103 103),Z7544,Z1125⟩,⟨Z1850,(R (R Z4895 u8 8) u72 72),Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z5674 u91 91),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3671,(R Z6952 u44 44),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4535,(R Z7712 u44 44),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2038,Z5220,Z2038,Z2038⟩,⟨Z2763,Z5864,Z2763,Z2763⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3868,Z7137,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1420,(R (R Z4754 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2223,(R (R Z5352 u84 84) u91 91),Z2223,Z2223⟩,⟨Z2958,(R Z6206 u44 44),Z2958,Z2958⟩⟩,⟨⟨(R Z932 u84 84),(R Z4126 u84 84),Z7334,(R Z932 u84 84)⟩,⟨Z1553,(R (R Z4822 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z5518,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3099 u128 128),Z6514,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u119 Z3254 119) 127),Z6610,(R u1 Z18 1)⟩,⟨Z993,Z4179,Z7374,Z993⟩,⟨(R u80 Z1646 80),(R (R (R Z4844 u8 8) u72 72) u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u64 Z2443 64),(R Z5563 u103 103),(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3531,(R Z6829 u98 98),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1151,Z4395,(R Z7588 u98 98),Z1151⟩,⟨(R u109 Z1906 109),Z5093,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z5722,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u12 Z471 12),Z3718,Z6987,(R u12 Z471 12)⟩,⟨Z1329,Z4608,(R Z7754 u98 98),Z1329⟩,⟨Z2083,(R Z5255 u91 91),Z2083,Z2083⟩,⟨Z2786,Z6006,Z2786,Z2786⟩⟩,⟨⟨Z714,(R (R Z3994 u8 8) u72 72),Z7215,Z714⟩,⟨(R u29 Z1469 29),(R (R Z4775 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2279,(R Z5399 u84 84),Z2279,Z2279⟩,⟨Z2988,Z6286,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z6734,Z35⟩,⟨Z1009,Z4231,Z7503,Z1009⟩,⟨Z1737,(R (R Z4862 u8 8) u72 72),Z1737,Z1737⟩,⟨(R u49 Z2502 49),Z5608,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3574,Z6851,(R Z269 u8 8)⟩,⟨(R u119 Z1184 119),Z4454,Z7637,(R u119 Z1184 119)⟩,⟨Z1954,Z5138,Z1954,Z1954⟩,⟨Z2665,(R Z5764 u103 103),Z2665,Z2665⟩⟩,⟨⟨Z510,Z3762,Z7050,Z510⟩,⟨Z1354,Z4659,(R Z7820 u44 44),Z1354⟩,⟨(R Z2160 u44 44),Z5281,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z2858 64),Z6081,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4013 u8 8) u72 72),(R Z7249 u98 98),(R u80 Z807 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z5435 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3026 127),Z6402,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,Z6768,(R u65 Z69 65)⟩,⟨Z1108,(R Z4298 u84 84),(R Z7525 u98 98),Z1108⟩,⟨Z1819,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2520 113),Z5647,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z300,Z3620,Z6896,Z300⟩,⟨Z1216,(R Z4506 u91 91),(R Z7688 u98 98),Z1216⟩,⟨(R Z1998 u55 55),Z5187,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z5800,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z560 u76 76),Z3842,Z7093,(R Z560 u76 76)⟩,⟨Z1382,Z4710,Z1382,Z1382⟩,⟨Z2204,(R Z5320 u84 84),Z2204,Z2204⟩,⟨(R u49 Z2901 49),Z6150,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4032 u8 8) u72 72),Z7309,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z4809 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z5474,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3070 64),(R Z6466 u44 44),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z6803,(R u65 Z125 65)⟩,⟨Z1133,Z4351,Z7552,Z1133⟩,⟨Z1854,(R (R Z4901 u8 8) u72 72),Z1854,Z1854⟩,⟨(R u113 Z2555 113),(R (R Z5683 u91 91) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3677,Z6959,Z406⟩,⟨Z1254,Z4542,Z7720,Z1254⟩,⟨Z2047,(R Z5227 u103 103),Z2047,Z2047⟩,⟨Z2770,Z5899,Z2770,Z2770⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3878,Z7165,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1424,(R (R Z4758 u8 8) u72 72),Z1424,Z1424⟩,⟨Z2230,(R (R Z5360 u84 84) u91 91),Z2230,Z2230⟩,⟨Z2965,Z6222,Z2965,Z2965⟩⟩,⟨⟨Z942,Z4135,Z7341,Z942⟩,⟨(R u29 Z1564 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),(R Z5523 u91 91),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3103 u128 128),(R Z6535 u98 98),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3277 64),(R Z6634 u44 44),(R u65 Z22 65)⟩,⟨Z997,Z4194,Z7390,Z997⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4849 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),Z5584,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z6833,(R u65 Z226 65)⟩,⟨Z1169,Z4407,Z7606,Z1169⟩,⟨Z1931,Z5106,Z1931,Z1931⟩,⟨Z2628,Z5734,Z2628,Z2628⟩⟩,⟨⟨Z478,Z3724,Z7001,Z478⟩,⟨Z1335,Z4616,Z7771,Z1335⟩,⟨(R u109 Z2116 109),(R Z5260 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 (R u119 Z2822 119) 127),Z6030,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z741,(R (R Z3999 u8 8) u72 72),Z7227,Z741⟩,⟨(R u29 Z1474 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u76 76),(R Z5404 u84 84),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2992,(R Z6362 u98 98),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,(R Z6738 u98 98),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4243,Z7507,(R u29 Z1057 29)⟩,⟨Z1783,(R (R Z4866 u8 8) u72 72),Z1783,Z1783⟩,⟨(R u113 Z2508 113),Z5613,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3579,Z6858,Z282⟩,⟨(R u119 Z1193 119),Z4462,(R Z7643 u98 98),(R u119 Z1193 119)⟩,⟨(R Z1971 u98 98),Z5145,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2675,Z5772,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z515 12),Z3767,Z7057,(R u12 Z515 12)⟩,⟨Z1358,Z4667,(R Z7830 u44 44),Z1358⟩,⟨Z2166,(R Z5288 u103 103),Z2166,Z2166⟩,⟨(R u119 Z2869 119),Z6102,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z7258 u44 44),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z4796 u8 8) u72 72) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z5451 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3033,Z6414,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R Z6772 u44 44),(R u1 Z90 1)⟩,⟨Z1116,(R Z4307 u84 84),Z7533,Z1116⟩,⟨Z1825,(R (R Z4885 u8 8) u72 72),Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R Z5659 u91 91),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3639,Z6921,(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),Z4519,(R Z7692 u98 98),(R Z1224 u8 8)⟩,⟨(R Z2002 u55 55),(R Z5205 u84 84),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2748,(R Z5819 u103 103),Z2748,Z2748⟩⟩,⟨⟨(R Z564 u91 91),Z3850,Z7107,(R Z564 u91 91)⟩,⟨Z1386,Z4715,Z1386,Z1386⟩,⟨(R Z2211 u44 44),(R Z5336 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),Z6178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,(R (R Z4038 u8 8) u72 72),(R Z7313 u44 44),Z906⟩,⟨(R u93 Z1530 93),(R (R (R Z4814 u8 8) u72 72) u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),Z5478,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3082,Z6486,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R Z6811 u44 44),(R u65 Z129 65)⟩,⟨Z1137,Z4359,Z7569,Z1137⟩,⟨Z1864,(R Z5065 u103 103),Z1864,Z1864⟩,⟨(R u49 Z2577 49),(R Z5693 u91 91),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3684,Z6965,(R u1 Z421 1)⟩,⟨(R u93 Z1286 93),Z4547,(R Z7735 u98 98),(R u93 Z1286 93)⟩,⟨(R Z2055 u8 8),Z5236,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2774,Z5954,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3892,Z7177,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1428,(R (R Z4762 u8 8) u72 72),Z1428,Z1428⟩,⟨Z2236,(R Z5373 u84 84),Z2236,Z2236⟩,⟨Z2972,Z6242,Z2972,Z2972⟩⟩,⟨⟨Z957,(R Z4143 u91 91),(R Z7346 u44 44),Z957⟩,⟨(R u93 Z1582 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2384 45),(R Z5529 u91 91),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6550 u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3281 64),Z6666,(R u65 Z26 65)⟩,⟨Z1001,Z4203,Z7492,Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4853 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),(R Z5595 u91 91),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,(R Z6840 u98 98),(R u65 Z239 65)⟩,⟨(R Z1173 u55 55),Z4416,(R Z7615 u44 44),(R Z1173 u55 55)⟩,⟨Z1940,(R Z5115 u91 91),Z1940,Z1940⟩,⟨Z2649,Z5747,Z2649,Z2649⟩⟩,⟨⟨Z502,Z3738,(R Z7009 u44 44),Z502⟩,⟨Z1343,(R Z4627 u103 103),(R Z7779 u44 44),Z1343⟩,⟨Z2133,Z5268,Z2133,Z2133⟩,⟨Z2840,Z6050,Z2840,Z2840⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4003 u8 8) u72 72) u91 91),Z7235,(R Z748 u16 16)⟩,⟨(R u29 Z1478 29),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2294 u76 76),(R Z5413 u84 84),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2996,Z6369,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,Z6742,(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R Z4255 u84 84),Z7514,(R u93 Z1082 93)⟩,⟨Z1800,(R (R Z4871 u8 8) u72 72),Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z5620,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3594,(R Z6866 u44 44),Z292⟩,⟨Z1202,(R Z4487 u91 91),Z7652,Z1202⟩,⟨(R Z1975 u98 98),Z5158,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2679 u84 84),Z5786,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u12 Z522 12),Z3795,Z7082,(R u12 Z522 12)⟩,⟨Z1366,Z4683,Z1366,Z1366⟩,⟨Z2178,Z5298,Z2178,Z2178⟩,⟨(R u119 Z2876 119),Z6118,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4023 u8 8) u72 72),Z7269,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z4801 u8 8) u72 72) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5460,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,Z6430,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,Z6794,(R u1 Z101 1)⟩,⟨Z1120,Z4326,(R Z7539 u44 44),Z1120⟩,⟨Z1834,(R (R Z4890 u8 8) u72 72),Z1834,Z1834⟩,⟨(R u49 Z2529 49),(R (R Z5664 u91 91) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z3645,Z6948,Z340⟩,⟨Z1236,Z4527,Z7702,Z1236⟩,⟨Z2032,Z5212,Z2032,Z2032⟩,⟨Z2757,(R Z5832 u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z579 12),Z3860,Z7125,(R u12 Z579 12)⟩,⟨(R u12 Z1416 12),Z4724,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2215,(R Z5345 u84 84),Z2215,Z2215⟩,⟨Z2946,(R Z6194 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z927,(R (R Z4043 u8 8) u72 72),Z7321,Z927⟩,⟨(R u93 Z1534 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z5490,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,Z6502,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3496,Z6818,(R u12 Z155 12)⟩,⟨Z1142,Z4371,Z7573,Z1142⟩,⟨(R Z1868 u98 98),(R Z5075 u84 84),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2590 49),(R Z5709 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3691,(R Z6975 u44 44),(R u65 Z446 65)⟩,⟨Z1307,Z4576,(R (R Z7741 u44 44) u98 98),Z1307⟩,⟨Z2070,Z5244,Z2070,Z2070⟩,⟨Z2778,Z5974,Z2778,Z2778⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z3982 u8 8) u72 72),Z7202,(R Z692 u16 16)⟩,⟨(R u12 Z1433 12),(R (R Z4766 u8 8) u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2240,(R Z5379 u84 84),Z2240,Z2240⟩,⟨Z2978,Z6258,Z2978,Z2978⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z4159 u103 103),(R Z7354 u98 98),(R (R Z983 u84 84) u91 91)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z4835 u8 8) u72 72),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2397 45),Z5539,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3173 64),(R Z6574 u44 44),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3207 u125 125) u128 128),Z6594,(R u1 Z8 1)⟩,⟨Z990,Z4174,(R Z7370 u44 44),Z990⟩,⟨(R u80 Z1638 80),(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2421 109),Z5556,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3506,Z6823,(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,Z4387,Z7582,Z1147⟩,⟨(R u45 Z1885 45),Z5089,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2605 113),Z5718,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3713,Z6984,(R u12 Z460 12)⟩,⟨Z1323,Z4603,(R (R Z7749 u44 44) u98 98),Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5250 u91 91) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2783,Z5994,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z3990 u8 8) u72 72),(R Z7208 u44 44),(R u80 Z708 80)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u91 91),(R (R (R Z4772 u8 8) u72 72) u91 91),(R (R (R Z1464 u76 76) u84 84) u91 91),(R (R (R Z1464 u76 76) u84 84) u91 91)⟩,⟨Z2273,(R Z5388 u84 84),Z2273,Z2273⟩,⟨Z2985,Z6270,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z6719,(R u65 Z31 65)⟩,⟨Z1006,(R Z4223 u103 103),Z7498,Z1006⟩,⟨Z1734,(R (R Z4859 u8 8) u72 72),Z1734,Z1734⟩,⟨(R u49 Z2494 49),Z5604,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z264,Z3569,Z6848,Z264⟩,⟨Z1180,Z4435,Z7634,Z1180⟩,⟨Z1948,Z5125,Z1948,Z1948⟩,⟨Z2654,Z5758,Z2654,Z2654⟩⟩,⟨⟨(R Z507 u76 76),Z3759,Z7024,(R Z507 u76 76)⟩,⟨Z1349,(R Z4643 u103 103),Z7803,Z1349⟩,⟨(R Z2157 u44 44),(R Z5277 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2855 64),Z6070,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z767,(R (R Z4010 u8 8) u72 72),Z7245,Z767⟩,⟨(R u93 Z1486 93),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z5432,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3015,Z6382,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,Z6756,(R u65 Z64 65)⟩,⟨Z1101,(R Z4280 u84 84),(R Z7522 u98 98),Z1101⟩,⟨Z1815,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z5633,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3615,Z6890,(R Z297 u72 72)⟩,⟨Z1210,(R Z4498 u91 91),(R Z7670 u44 44),Z1210⟩,⟨Z1986,(R Z5170 u103 103),Z1986,Z1986⟩,⟨(R u119 (R u113 Z2708 113) 119),Z5797,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z551,Z3813,Z7087,Z551⟩,⟨Z1377,Z4699,Z1377,Z1377⟩,⟨(R Z2187 u98 98),(R Z5316 u84 84),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2892 u128 128),Z6138,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4029 u8 8) u72 72),Z7285,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z4806 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z5468,Z2329,Z2329⟩,⟨(R u64 Z3063 64),(R Z6454 u98 98),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z6799 u44 44),(R u65 Z116 65)⟩,⟨Z1128,(R Z4339 u103 103),(R Z7546 u44 44),Z1128⟩,⟨Z1851,(R (R Z4896 u8 8) u72 72),Z1851,Z1851⟩,⟨(R u113 Z2550 113),(R Z5676 u91 91),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3672,Z6953,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),Z4538,(R Z7713 u44 44),(R Z1251 u72 72)⟩,⟨Z2041,Z5222,Z2041,Z2041⟩,⟨Z2764,Z5866,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3873,(R Z7138 u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1421 12),(R (R Z4755 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2224,(R (R Z5353 u84 84) u91 91),Z2224,Z2224⟩,⟨Z2959,(R Z6207 u44 44),Z2959,Z2959⟩⟩,⟨⟨(R Z933 u84 84),(R Z4127 u84 84),(R Z7336 u44 44),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z4823 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z5519,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u128 128),Z6522,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6618,(R u65 Z19 65)⟩,⟨Z994,Z4182,(R Z7377 u44 44),Z994⟩,⟨(R u80 Z1649 80),(R (R (R Z4845 u8 8) u72 72) u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u64 Z2449 64),Z5568,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z194,Z3533,Z6830,Z194⟩,⟨Z1154,Z4399,(R (R Z7590 u44 44) u98 98),Z1154⟩,⟨(R Z1920 u103 103),Z5099,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z5723,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3719,(R (R Z6994 u44 44) u98 98),(R u12 Z472 12)⟩,⟨Z1330,Z4611,(R Z7761 u98 98),Z1330⟩,⟨(R u45 Z2084 45),(R Z5256 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z6010,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z715,(R (R Z3995 u8 8) u72 72),Z7216,Z715⟩,⟨(R u29 Z1470 29),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2280,(R Z5400 u84 84),Z2280,Z2280⟩,⟨Z2989,Z6350,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z6735,(R u1 Z36 1)⟩,⟨Z1042,Z4234,Z7504,Z1042⟩,⟨Z1765,(R (R Z4863 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R Z5609 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3575,Z6853,(R Z270 u8 8)⟩,⟨(R u119 Z1187 119),Z4455,Z7638,(R u119 Z1187 119)⟩,⟨Z1960,Z5139,Z1960,Z1960⟩,⟨Z2666,(R Z5765 u103 103),Z2666,Z2666⟩⟩,⟨⟨(R Z511 u76 76),Z3763,Z7054,(R Z511 u76 76)⟩,⟨Z1355,Z4662,(R Z7821 u44 44),Z1355⟩,⟨Z2161,Z5282,Z2161,Z2161⟩,⟨Z2859,Z6082,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4014 u8 8) u72 72),(R (R Z7250 u44 44) u98 98),(R u80 Z813 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z5436,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3028,Z6406,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3384,(R Z6769 u98 98),(R Z87 u98 98)⟩,⟨Z1111,(R Z4300 u84 84),(R Z7526 u98 98),Z1111⟩,⟨Z1821,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z5648,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z315,Z3632,Z6906,Z315⟩,⟨Z1219,(R Z4507 u91 91),(R Z7689 u98 98),Z1219⟩,⟨Z1999,Z5188,Z1999,Z1999⟩,⟨(R u119 (R u113 Z2720 113) 119),Z5811,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z3843,Z7095,(R (R Z561 u76 76) u91 91)⟩,⟨Z1383,Z4711,Z1383,Z1383⟩,⟨Z2207,(R Z5323 u84 84),Z2207,Z2207⟩,⟨(R u113 Z2921 113),Z6158,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,(R (R Z4034 u8 8) u72 72),(R Z7310 u98 98),Z883⟩,⟨(R u93 Z1527 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z5475,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3076 u44 44),Z6470,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z6806,(R u65 Z126 65)⟩,⟨Z1134,Z4354,Z7554,Z1134⟩,⟨Z1861,Z5058,Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R (R Z5684 u91 91) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3679,Z6962,(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z4543,Z7725,(R u29 Z1255 29)⟩,⟨Z2051,Z5231,Z2051,Z2051⟩,⟨Z2771,Z5907,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3879,Z7174,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1425 12),(R (R Z4759 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2231,(R (R Z5361 u84 84) u91 91),Z2231,Z2231⟩,⟨Z2968,Z6226,Z2968,Z2968⟩⟩,⟨⟨Z943,Z4138,(R Z7343 u98 98),Z943⟩,⟨(R u29 Z1565 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),(R (R Z5524 u91 91) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3104 u128 128),(R Z6538 u98 98),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3278 64),(R Z6641 u44 44),(R u65 Z23 65)⟩,⟨Z998,Z4196,Z7489,Z998⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4850 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),(R Z5587 u91 91),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3542,Z6834,(R u65 Z227 65)⟩,⟨(R Z1170 u55 55),Z4411,Z7607,(R Z1170 u55 55)⟩,⟨Z1935,(R Z5107 u103 103),Z1935,Z1935⟩,⟨Z2645,Z5743,Z2645,Z2645⟩⟩,⟨⟨Z491,Z3733,(R Z7002 u44 44),Z491⟩,⟨Z1336,(R Z4623 u103 103),Z7773,Z1336⟩,⟨(R u109 Z2121 109),Z5264,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u119 Z2828 119) 127),Z6034,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4000 u8 8) u72 72),Z7230,(R Z745 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z4780 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2291 u76 76),(R Z5405 u84 84),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2993,Z6365,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z6739,(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4246,Z7509,(R u93 Z1070 93)⟩,⟨Z1787,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1787,Z1787⟩,⟨(R u113 Z2509 113),Z5615,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3589,Z6860,Z283⟩,⟨(R u119 Z1194 119),(R Z4470 u91 91),(R Z7644 u98 98),(R u119 Z1194 119)⟩,⟨(R Z1972 u98 98),Z5148,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2676 u84 84),Z5775,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u12 Z517 12),Z3773,Z7059,(R u12 Z517 12)⟩,⟨Z1359,Z4675,Z7835,Z1359⟩,⟨Z2172,(R Z5289 u103 103),Z2172,Z2172⟩,⟨(R u119 Z2870 119),Z6106,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z4019 u8 8) u72 72) u103 103),Z7262,(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z4797 u8 8) u72 72) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),Z5454,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3037 127),Z6418,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z6773,(R u1 Z91 1)⟩,⟨Z1117,Z4314,Z7534,Z1117⟩,⟨Z1828,(R (R Z4886 u8 8) u72 72),Z1828,Z1828⟩,⟨(R u49 Z2525 49),(R Z5660 u91 91),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3641,(R Z6925 u44 44),(R Z322 u8 8)⟩,⟨(R Z1226 u8 8),(R Z4522 u103 103),(R Z7694 u98 98),(R Z1226 u8 8)⟩,⟨(R Z2003 u55 55),(R Z5206 u84 84),(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2749,(R Z5820 u103 103),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z567 12),Z3854,Z7112,(R u12 Z567 12)⟩,⟨Z1413,Z4716,Z1413,Z1413⟩,⟨(R Z2212 u44 44),(R (R Z5340 u84 84) u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),Z6182,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,(R (R Z4039 u8 8) u72 72),Z7314,Z907⟩,⟨(R u93 Z1531 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z5479,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3086,(R Z6494 u98 98),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z6812,(R u65 Z130 65)⟩,⟨Z1138,Z4362,Z7570,Z1138⟩,⟨(R Z1865 u98 98),Z5069,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2578 49),(R Z5702 u91 91),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,Z6966,(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z4548,(R Z7736 u98 98),(R u93 Z1287 93)⟩,⟨(R Z2056 u8 8),(R Z5239 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2775,Z5958,Z2775,Z2775⟩⟩,⟨⟨Z671,(R (R Z3978 u8 8) u72 72),Z7180,Z671⟩,⟨(R u12 Z1429 12),(R (R Z4763 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2237,(R Z5376 u84 84),Z2237,Z2237⟩,⟨Z2973,Z6246,Z2973,Z2973⟩⟩,⟨⟨Z959,Z4146,Z7347,Z959⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z4832 u8 8) u72 72),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2386 45),(R Z5530 u91 91),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R Z6558 u98 98),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3282 64),Z6678,(R u65 Z27 65)⟩,⟨Z1002,(R Z4206 u91 91),Z7493,Z1002⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4854 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2479 80),(R Z5596 u91 91),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z244,Z3550,(R (R Z6841 u44 44) u98 98),Z244⟩,⟨(R Z1174 u55 55),(R Z4422 u91 91),Z7618,(R Z1174 u55 55)⟩,⟨Z1943,Z5117,Z1943,Z1943⟩,⟨Z2650,Z5748,Z2650,Z2650⟩⟩,⟨⟨Z503,Z3739,Z7010,Z503⟩,⟨Z1344,(R Z4630 u103 103),Z7789,Z1344⟩,⟨Z2136,(R Z5269 u103 103),Z2136,Z2136⟩,⟨(R u64 Z2851 64),Z6054,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z750,(R (R (R Z4004 u8 8) u72 72) u91 91),Z7239,Z750⟩,⟨(R u29 Z1479 29),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2297 45),(R Z5415 u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z6370,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,Z6743,(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R Z4262 u84 84),(R Z7515 u44 44),(R u93 Z1083 93)⟩,⟨Z1801,(R (R Z4872 u8 8) u72 72),Z1801,Z1801⟩,⟨(R u113 Z2513 113),Z5621,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3595,(R Z6867 u44 44),Z293⟩,⟨Z1203,(R Z4490 u91 91),(R Z7653 u44 44),Z1203⟩,⟨(R Z1976 u98 98),Z5163,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2680 u84 84),(R Z5789 u103 103),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z524,Z3799,Z7083,Z524⟩,⟨Z1368,Z4686,Z1368,Z1368⟩,⟨(R Z2183 u98 98),Z5307,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2878,Z6122,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4024 u8 8) u72 72),(R Z7272 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z5461,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3053 64),Z6438,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,Z6795,(R u1 Z102 1)⟩,⟨Z1121,Z4327,Z7540,Z1121⟩,⟨Z1837,(R (R Z4891 u8 8) u72 72),Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z5666 u91 91),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3649,(R Z6949 u98 98),Z343⟩,⟨Z1242,Z4530,(R Z7705 u44 44),Z1242⟩,⟨Z2033,Z5213,Z2033,Z2033⟩,⟨Z2759,(R Z5833 u103 103),Z2759,Z2759⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3861,(R Z7128 u98 98),(R (R u12 Z586 12) u16 16)⟩,⟨Z1417,(R (R Z4751 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2217,(R Z5348 u84 84),Z2217,Z2217⟩,⟨Z2947,Z6198,Z2947,Z2947⟩⟩,⟨⟨Z928,(R (R Z4044 u8 8) u72 72),(R Z7325 u44 44),Z928⟩,⟨(R u93 Z1535 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z5503,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,Z6503,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3498,(R Z6819 u98 98),(R u12 Z161 12)⟩,⟨Z1143,(R Z4374 u91 91),Z7575,Z1143⟩,⟨Z1869,(R Z5078 u84 84),Z1869,Z1869⟩,⟨(R u49 Z2591 49),Z5710,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3707,Z6976,(R u65 Z447 65)⟩,⟨Z1315,Z4584,(R Z7742 u98 98),Z1315⟩,⟨Z2073,Z5245,Z2073,Z2073⟩,⟨Z2779,Z5978,Z2779,Z2779⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z3983 u8 8) u72 72),Z7203,(R Z693 u16 16)⟩,⟨Z1452,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1452,Z1452⟩,⟨Z2241,(R Z5380 u84 84),Z2241,Z2241⟩,⟨Z2979,Z6262,Z2979,Z2979⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4162,(R (R Z7355 u44 44) u98 98),(R (R Z984 u84 84) u91 91)⟩,⟨Z1606,(R (R Z4836 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z5540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,(R Z6575 u44 44),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3208 u125 125) u128 128),(R Z6602 u44 44),(R u1 Z11 1)⟩,⟨Z991,Z4175,Z7371,Z991⟩,⟨(R u80 Z1640 80),(R (R (R Z4842 u8 8) u72 72) u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5557,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3527,Z6824,(R (R Z191 u76 76) u84 84)⟩,⟨Z1148,Z4388,Z7583,Z1148⟩,⟨(R u45 Z1886 45),(R Z5090 u91 91),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5720,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z465,Z3715,(R Z6985 u44 44),Z465⟩,⟨Z1327,Z4606,(R (R Z7751 u44 44) u98 98),Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5253 u91 91),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2784,Z5998,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z3991 u8 8) u72 72),Z7209,(R u80 Z709 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4773 u8 8) u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2274,(R (R Z5392 u84 84) u103 103),Z2274,Z2274⟩,⟨Z2986,Z6274,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R Z6724 u44 44),(R u65 Z32 65)⟩,⟨Z1007,Z4227,Z7501,Z1007⟩,⟨Z1735,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z5605,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3570,(R Z6849 u44 44),Z267⟩,⟨(R u119 Z1181 119),(R Z4439 u103 103),Z7635,(R u119 Z1181 119)⟩,⟨Z1950,(R (R Z5130 u91 91) u103 103),Z1950,Z1950⟩,⟨Z2660,Z5759,Z2660,Z2660⟩⟩,⟨⟨(R Z508 u76 76),Z3760,Z7029,(R Z508 u76 76)⟩,⟨Z1352,Z4651,Z7810,Z1352⟩,⟨(R Z2158 u44 44),Z5278,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2856,(R Z6074 u44 44),Z2856,Z2856⟩⟩,⟨⟨Z776,(R (R Z4011 u8 8) u72 72),Z7246,Z776⟩,⟨(R u93 Z1487 93),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5433,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3020 u63 63),Z6390,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R Z6757 u44 44),(R u65 Z66 65)⟩,⟨Z1102,(R Z4286 u84 84),(R Z7523 u98 98),Z1102⟩,⟨(R Z1817 u103 103),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),Z5634,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3616,Z6892,Z298⟩,⟨Z1212,(R Z4499 u91 91),(R Z7671 u44 44),Z1212⟩,⟨Z1990,Z5174,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z5798,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,Z3823,(R Z7088 u44 44),Z556⟩,⟨Z1380,Z4702,Z1380,Z1380⟩,⟨(R Z2188 u98 98),(R Z5317 u84 84),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2893,(R Z6142 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4030 u8 8) u72 72),Z7307,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4807 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z5469,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3065 64),Z6458,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z6800,(R u65 Z117 65)⟩,⟨Z1131,(R Z4340 u103 103),(R Z7547 u44 44),Z1131⟩,⟨Z1852,(R (R Z4898 u8 8) u72 72),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z5678 u91 91),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3674,Z6954,(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4539,(R Z7715 u44 44),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2042,(R Z5223 u91 91),Z2042,Z2042⟩,⟨Z2768,Z5869,Z2768,Z2768⟩⟩,⟨⟨Z618,Z3874,(R Z7152 u44 44),Z618⟩,⟨Z1422,(R (R (R Z4756 u8 8) u72 72) u91 91),Z1422,Z1422⟩,⟨Z2225,(R (R Z5354 u84 84) u91 91),Z2225,Z2225⟩,⟨Z2962,Z6210,Z2962,Z2962⟩⟩,⟨⟨Z936,Z4130,Z7337,Z936⟩,⟨(R u29 Z1555 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),(R Z5521 u91 91),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3101 u128 128),Z6526,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3275 64),Z6622,(R u65 Z20 65)⟩,⟨Z995,Z4183,(R Z7378 u44 44),Z995⟩,⟨(R Z1654 u128 128),(R (R (R Z4846 u8 8) u72 72) u91 91),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5569,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,Z6831,(R u1 Z195 1)⟩,⟨Z1160,Z4402,Z7599,Z1160⟩,⟨Z1924,Z5102,Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R Z5728 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3721,(R Z6995 u98 98),(R u12 Z475 12)⟩,⟨Z1332,Z4614,(R Z7769 u44 44),Z1332⟩,⟨(R u45 Z2095 45),Z5258,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 (R u119 Z2818 119) 127),Z6018,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨Z722,(R (R Z3996 u8 8) u72 72),(R Z7220 u44 44),Z722⟩,⟨(R u29 Z1472 29),(R (R Z4777 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2282,(R Z5401 u84 84),Z2282,Z2282⟩,⟨Z2990,Z6354,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z6736,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4235,(R Z7505 u44 44),(R u29 Z1044 29)⟩,⟨Z1770,(R (R Z4864 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z5610,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3577,(R Z6856 u44 44),(R Z273 u8 8)⟩,⟨(R u119 Z1190 119),Z4458,Z7640,(R u119 Z1190 119)⟩,⟨Z1964,(R Z5140 u103 103),Z1964,Z1964⟩,⟨Z2668,(R Z5766 u103 103),Z2668,Z2668⟩⟩,⟨⟨Z512,Z3764,Z7055,Z512⟩,⟨Z1356,Z4663,(R Z7824 u44 44),Z1356⟩,⟨(R Z2162 u44 44),Z5283,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z2860 64),Z6090,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4015 u8 8) u72 72),(R Z7252 u98 98),(R u80 Z819 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5438,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u127 Z3030 127),Z6407,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z6770,Z88⟩,⟨Z1112,(R Z4304 u84 84),Z7531,Z1112⟩,⟨Z1822,(R (R Z4883 u8 8) u72 72),Z1822,Z1822⟩,⟨Z2522,(R Z5654 u91 91),Z2522,Z2522⟩⟩,⟨⟨Z316,Z3633,(R Z6910 u44 44),Z316⟩,⟨(R Z1222 u8 8),Z4514,(R (R Z7690 u44 44) u98 98),(R Z1222 u8 8)⟩,⟨(R Z2000 u55 55),(R Z5193 u84 84),(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨(R u113 Z2726 113),Z5812,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z3847,Z7096,(R (R Z562 u76 76) u91 91)⟩,⟨Z1384,Z4712,Z1384,Z1384⟩,⟨Z2209,(R Z5325 u84 84),Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6162,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z894,(R (R Z4035 u8 8) u72 72),Z7311,Z894⟩,⟨(R u93 Z1528 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z5476,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3080,Z6474,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,Z6807,(R u65 Z127 65)⟩,⟨Z1135,Z4356,Z7559,Z1135⟩,⟨Z1862,Z5059,Z1862,Z1862⟩,⟨(R Z2574 u98 98),(R (R Z5685 u91 91) u103 103),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,Z6963,(R u1 Z414 1)⟩,⟨(R u29 Z1260 29),Z4544,(R Z7733 u98 98),(R u29 Z1260 29)⟩,⟨(R Z2052 u8 8),Z5232,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2772,Z5935,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3881,Z7175,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1426,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1426,Z1426⟩,⟨Z2232,(R Z5363 u84 84),Z2232,Z2232⟩,⟨Z2969,Z6238,Z2969,Z2969⟩⟩,⟨⟨Z953,Z4139,Z7344,Z953⟩,⟨(R u29 Z1567 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,(R Z5525 u91 91),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6542 u44 44) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3279 64),Z6654,(R u65 Z24 65)⟩,⟨Z999,Z4199,Z7490,Z999⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R (R Z5590 u91 91) u103 103),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z232 65),Z3543,Z6836,(R u65 Z232 65)⟩,⟨(R Z1171 u55 55),Z4414,(R Z7612 u44 44),(R Z1171 u55 55)⟩,⟨Z1936,Z5111,Z1936,Z1936⟩,⟨Z2646,Z5744,Z2646,Z2646⟩⟩,⟨⟨Z492,Z3735,Z7003,Z492⟩,⟨Z1337,(R Z4625 u103 103),(R Z7776 u44 44),Z1337⟩,⟨(R u109 Z2122 109),Z5265,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z6038,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4001 u8 8) u72 72) u91 91),(R Z7231 u44 44),(R Z746 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4781 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2292 u76 76),(R Z5408 u84 84),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2994,Z6366,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z6740,(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4247,(R Z7512 u98 98),(R u93 Z1076 93)⟩,⟨Z1788,(R (R Z4869 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u113 Z2510 113),(R Z5617 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3591,(R Z6863 u44 44),Z290⟩,⟨Z1195,(R Z4479 u91 91),(R (R Z7645 u44 44) u98 98),Z1195⟩,⟨(R Z1973 u98 98),Z5150,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2677 u84 84),Z5777,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z518 12),Z3793,(R Z7061 u44 44),(R u12 Z518 12)⟩,⟨Z1362,Z4678,Z7846,Z1362⟩,⟨Z2174,Z5294,Z2174,Z2174⟩,⟨(R u119 Z2872 119),Z6107,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R Z4020 u8 8) u72 72) u103 103),Z7266,(R u80 (R Z827 u72 72) 80)⟩,⟨Z1500,(R (R Z4799 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5455,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u127 Z3042 127),(R Z6422 u44 44),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,Z6774,(R u1 Z92 1)⟩,⟨Z1118,Z4316,Z7536,Z1118⟩,⟨Z1830,(R (R Z4887 u8 8) u72 72),Z1830,Z1830⟩,⟨(R u49 Z2526 49),(R Z5661 u91 91),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3642,Z6946,(R Z323 u8 8)⟩,⟨Z1229,(R Z4523 u103 103),Z7697,Z1229⟩,⟨Z2030,Z5209,Z2030,Z2030⟩,⟨Z2750,(R Z5821 u103 103),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z568 12),Z3856,(R Z7121 u44 44),(R u12 Z568 12)⟩,⟨Z1414,Z4722,Z1414,Z1414⟩,⟨(R Z2213 u44 44),(R Z5341 u84 84),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2939 113),Z6186,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,(R (R Z4040 u8 8) u72 72),Z7315,Z908⟩,⟨(R u93 Z1532 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R Z5485 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3087,Z6498,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z6813,Z139⟩,⟨Z1139,Z4364,(R Z7571 u44 44),Z1139⟩,⟨(R Z1866 u98 98),Z5070,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2579 49),(R Z5705 u91 91),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3689,Z6971,(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z4556,(R Z7738 u98 98),(R u93 Z1299 93)⟩,⟨Z2067,Z5240,Z2067,Z2067⟩,⟨Z2776,Z5962,Z2776,Z2776⟩⟩,⟨⟨Z688,(R (R Z3979 u8 8) u72 72),(R Z7181 u44 44),Z688⟩,⟨(R u12 Z1430 12),(R (R Z4764 u8 8) u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2238,(R Z5377 u84 84),Z2238,Z2238⟩,⟨Z2975,Z6250,Z2975,Z2975⟩⟩,⟨⟨Z960,Z4147,Z7348,Z960⟩,⟨(R u93 Z1593 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z5533,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3169 64),(R Z6562 u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3283 64),Z6681,(R u65 Z28 65)⟩,⟨Z1003,Z4210,(R Z7494 u44 44),Z1003⟩,⟨Z1723,(R (R Z4855 u8 8) u72 72),Z1723,Z1723⟩,⟨(R Z2482 u128 128),Z5598,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z247,Z3563,(R Z6842 u98 98),Z247⟩,⟨Z1175,Z4426,Z7620,Z1175⟩,⟨Z1945,(R Z5119 u103 103),Z1945,Z1945⟩,⟨Z2651,Z5750,Z2651,Z2651⟩⟩,⟨⟨Z504,Z3741,(R Z7016 u44 44),Z504⟩,⟨Z1345,(R Z4635 u103 103),(R Z7797 u44 44),Z1345⟩,⟨Z2145,Z5271,Z2145,Z2145⟩,⟨Z2852,Z6058,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4006 u8 8) u72 72),Z7240,(R u80 Z755 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z5419 u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2998,Z6371,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z6745,(R u1 Z45 1)⟩,⟨Z1091,(R (R Z4265 u84 84) u91 91),Z7516,Z1091⟩,⟨(R Z1812 u103 103),(R (R Z4873 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),(R Z5628 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3596,Z6869,(R Z294 u72 72)⟩,⟨Z1205,(R Z4491 u91 91),Z7661,Z1205⟩,⟨Z1978,(R Z5165 u103 103),Z1978,Z1978⟩,⟨Z2681,(R Z5792 u103 103),Z2681,Z2681⟩⟩,⟨⟨Z525,Z3800,Z7084,Z525⟩,⟨Z1369,Z4687,Z1369,Z1369⟩,⟨(R Z2184 u98 98),Z5308,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2879,Z6126,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4026 u8 8) u72 72),(R Z7273 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z5464,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6442,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R Z6796 u98 98),(R u1 Z103 1)⟩,⟨Z1122,Z4334,Z7541,Z1122⟩,⟨(R Z1844 u44 44),(R (R Z4892 u8 8) u72 72),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2531 49),(R Z5670 u91 91),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3651,Z6950,(R Z347 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4531,Z7706,(R (R Z1248 u72 72) u84 84)⟩,⟨Z2035,(R Z5214 u103 103),Z2035,Z2035⟩,⟨Z2760,(R Z5835 u103 103),Z2760,Z2760⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3864,(R Z7129 u98 98),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1418,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1418,Z1418⟩,⟨Z2218,(R Z5349 u84 84),Z2218,Z2218⟩,⟨Z2953,Z6202,Z2953,Z2953⟩⟩,⟨⟨(R Z930 u84 84),Z4122,Z7329,(R Z930 u84 84)⟩,⟨(R u93 Z1536 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z5504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,(R Z6506 u44 44),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3500,Z6820,(R Z164 u8 8)⟩,⟨Z1144,(R Z4375 u91 91),Z7576,Z1144⟩,⟨(R Z1870 u98 98),(R Z5079 u84 84),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z5713,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u65 Z452 65),Z3708,Z6977,(R u65 Z452 65)⟩,⟨Z1316,(R Z4591 u103 103),(R Z7743 u98 98),Z1316⟩,⟨(R Z2077 u103 103),(R Z5247 u91 91),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2780,Z5982,Z2780,Z2780⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z3984 u8 8) u72 72),Z7204,(R Z694 u16 16)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R Z4769 u8 8) u72 72),(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨Z2269,(R Z5385 u84 84),Z2269,Z2269⟩,⟨Z2982,(R Z6265 u44 44),Z2982,Z2982⟩⟩,⟨⟨(R Z985 u84 84),Z4163,(R Z7356 u98 98),(R Z985 u84 84)⟩,⟨(R u64 Z1624 64),(R (R (R Z4838 u8 8) u72 72) u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5547,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3202,Z6578,Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39266 ok39266)
