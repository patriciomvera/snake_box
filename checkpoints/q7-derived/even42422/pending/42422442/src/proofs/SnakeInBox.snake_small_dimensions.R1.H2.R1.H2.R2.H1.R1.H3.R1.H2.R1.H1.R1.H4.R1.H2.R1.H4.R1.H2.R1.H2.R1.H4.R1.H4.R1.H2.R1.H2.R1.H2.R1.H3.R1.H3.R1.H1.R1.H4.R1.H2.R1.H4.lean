import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733699330375708) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1080963976596471836) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 1130531060825522212) (lf 14832672909) (lf 14832672909)) (lf 141303419347177)) (node (node (lf 9597722763) (lf 954857684640227372) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 7379508371979579588652) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986683975) (lf 107761266884616) (lf 7986683975) (lf 7986683975)) (lf 1153055660596461752)) (node (node (lf 114358941221000) (lf 1144019869408149568) (lf 114358941221000) (lf 114358941221000)) (node (lf 1564851) (lf 7822284278442500816950) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 118758262374436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506491)) (node (node (lf 85837127663780156267462668) (lf 6715425569931664982032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 1044920335097200652) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1153029267886997542) (lf 16040927463) (lf 16040927463)) (lf 3178869))) (node (node (node (lf 1204363) (lf 1008892084880957468) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 6420241643651337650206) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059750949006) (lf 140748629696550) (lf 122059750949006) (lf 122059750949006)) (lf 7852679253)) (node (node (lf 86321394720901) (lf 1008901984982138926) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 8265042159511796252716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368585) (lf 7305793433487435923464) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 12147925139) (lf 131955624009812) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1080980471687053376) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 17181376568) (lf 942183) (lf 942183)) (lf 3227975)) (node (node (lf 1335331) (lf 1080969473349386256) (lf 1335331) (lf 1335331)) (node (lf 13490512007) (lf 1130531059751780372) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 1153055657374416952) (lf 132506789388489) (lf 132506789388489)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 819744752982736926) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 7084360459103108497438) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 1130531062973005892) (lf 15101206729) (lf 15101206729)) (lf 8523800631)) (node (node (lf 87420906365067) (lf 1008913530995081268) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107859607) (lf 9371765740242601426990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1153052355618258952) (lf 1728667) (lf 1728667)) (lf 3449251)) (node (node (lf 3691241495) (lf 7084252365015470014480) (lf 3691241495) (lf 3691241495)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 134154915053656) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 1026919682161262724) (lf 7084261378811794538524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 13154607172) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1153052359779008582) (lf 132507057873069) (lf 132507057873069)) (lf 783715955024183312))) (node (node (node (lf 10134610055) (lf 1144003926154002462) (lf 10134610055) (lf 10134610055)) (node (lf 368657) (lf 1080973872335487006) (lf 368657) (lf 368657)) (node (lf 64327403610181) (lf 1130538760359821392) (lf 64327403610181) (lf 64327403610181)) (lf 16577798361)) (node (node (lf 1187857) (lf 1008913531129298998) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 9002839851673342902292) (lf 794719) (lf 794719)) (lf 3490077)) (node (node (lf 14564139145) (lf 6420241635954756255760) (lf 14564139145) (lf 14564139145)) (node (lf 17114325151) (lf 1130522262853320712) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 7969876235535350530084) (lf 15638241445) (lf 15638241445)) (lf 3309923)) (node (node (lf 466983) (lf 7084333436405832597532) (lf 466983) (lf 466983)) (node (lf 119310502109321) (lf 16375832692) (lf 119310502109321) (lf 119310502109321)) (lf 132507192058031) (lf 1008885487811190800)))) (node (node (node (node (lf 548875) (lf 878301993364799516) (lf 548875) (lf 548875)) (node (lf 15772000427) (lf 8265006121918684200988) (lf 15772000427) (lf 15772000427)) (node (lf 120960239304844) (lf 140748495478820) (lf 120960239304844) (lf 120960239304844)) (lf 9445818464107210014928)) (node (node (lf 1155085) (lf 1008913530458210348) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986536471) (lf 134149546344456) (lf 7986536471) (lf 7986536471)) (lf 7852630109)) (node (node (lf 10134659219) (lf 954873085252239432) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 7822320307239519846454) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 135250937036836) (lf 141302345490649) (lf 141302345490649)) (lf 3408193)) (node (node (lf 990895282651873428) (lf 8264952072126085890064) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 16845488142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 1153049059096592422) (lf 16577847527) (lf 16577847527)) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 131951864864796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 7822194193255813709854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1130517868027969592) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 10537279629) (lf 1144009971319988270) (lf 10537279629) (lf 10537279629)) (node (lf 31339772796951) (lf 1080980470344876076) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843417) (lf 1153029265873731592) (lf 1843417) (lf 1843417)) (lf 17249067201)) (node (node (lf 14295474325) (lf 131956429054048) (lf 14295474325) (lf 14295474325)) (node (lf 499757) (lf 1144046259633373248) (lf 499757) (lf 499757)) (node (lf 942147) (lf 127556503011396) (lf 942147) (lf 942147)) (lf 3195211)) (node (node (lf 417827) (lf 1080973871395962896) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1153030369411907652) (lf 1925227) (lf 1925227)) (lf 3506559))) (node (node (node (lf 13221798021) (lf 864777994370547742) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 1080962877219045406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 1130522267014070342) (lf 15101206673) (lf 15101206673)) (lf 17114783975)) (node (node (lf 9731956871) (lf 1144013269854748707) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 1080969475362652206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 17181016076) (lf 794717) (lf 794717)) (lf 3195149)) (node (node (lf 10671546503) (lf 1080949682139791376) (lf 10671546503) (lf 10671546503)) (node (lf 4228243487) (lf 738675560167014408) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 17181868148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539291)) (node (node (lf 88859811120685952352403462) (lf 9371657643955939688476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 16845946950) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177901) (lf 1153049061915164752) (lf 16175177901) (lf 16175177901)) (lf 819734300642795536))) (node (node (node (lf 13355901063) (lf 878297596391964716) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 1080987066475216926) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 140751985139800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248985305)) (node (node (lf 5435957263) (lf 1144021519950659638) (lf 5435957263) (lf 5435957263)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (node (lf 778271) (lf 9003056024455457079316) (lf 778271) (lf 778271)) (lf 3440927)) (node (node (lf 972878684649324680) (lf 7379472327789397770256) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 141300197728441) (lf 1130534357481406472) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 1153030367264423972) (lf 16443547845) (lf 16443547845)) (lf 3309929)) (node (node (lf 7046897703) (lf 1080959578549895196) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035209) (lf 2097307) (lf 128107132035209) (lf 128107132035209)) (lf 17114718443) (lf 131954482741264)))) (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 16040730823) (lf 1130512369261789222) (lf 16040730823) (lf 16040730823)) (lf 1153054011597586640)) (node (node (lf 24740957888517) (lf 1144008871808360492) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973740197) (lf 1080963977670213676) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422855913029654) (lf 7969732104954111623176) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 208914457788476)) (node (node (lf 7748434236364146507923) (lf 131954818703432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 1080980471015964726) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 114360350015526) (lf 141302345474257) (lf 141302345474257)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 7379517363785671557136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369576645) (lf 1044920335231418382) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 7969885253729721565240) (lf 16577781927) (lf 16577781927)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 1144021518205829148) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 6641611579735509680158) (lf 1433647) (lf 1433647)) (node (lf 1843409) (lf 1130538758749208632) (lf 1843409) (lf 1843409)) (lf 16443547861)) (node (node (lf 11610988677) (lf 864790088797028387) (lf 11610988677) (lf 11610988677)) (node (lf 65424633258007) (lf 7084360467899201519662) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 1153030365385375752) (lf 1827037) (lf 1827037)) (lf 17248821441)) (node (node (lf 99516339626117) (lf 1144037459110920259) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559197) (lf 9371954905720602493000) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 118760544075846) (lf 1990885) (lf 1990885)) (lf 3244369)) (node (node (lf 1466531) (lf 9371900831738748370960) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 1130538756467507222) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 8560262135479863541828) (lf 16040960235) (lf 16040960235)) (lf 702640711203520528))) (node (node (node (lf 1543626759) (lf 954849988058832926) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1080963976730689566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130534361642156102) (lf 1728595) (lf 1728595)) (lf 140204310323383)) (node (node (lf 96217938911371) (lf 864791194952532022) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 1080973873409228846) (lf 1515577) (lf 1515577)) (node (lf 761885) (lf 90169885884436) (lf 761885) (lf 761885)) (lf 3326223)) (node (node (lf 819742003734659206) (lf 6641539514444890226704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 828747552714588168) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181)) (lf 3473761)) (node (node (lf 1035927981531652258) (lf 7084324429206577840156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 14496784472) (lf 119310502125765) (lf 119310502125765)) (lf 69826438324271) (lf 864770297789153296))) (node (node (node (lf 9731907719) (lf 819749701120606252) (lf 9731907719) (lf 9731907719)) (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 1130538761970434152) (lf 119311307415701) (lf 119311307415701)) (lf 17248887001)) (node (node (lf 114908697059469) (lf 954868679756505152) (lf 114908697059469) (lf 114908697059469)) (node (lf 516147) (lf 1080973873811882036) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 17181098006) (lf 15101321375) (lf 15101321375)) (lf 3277107)) (node (node (lf 253979) (lf 9371720687753653223440) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 140747891343368) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 9003056033251550101540) (lf 1892455) (lf 1892455)) (lf 3260781)) (node (node (lf 860197) (lf 7379508363183486566428) (lf 860197) (lf 860197)) (node (lf 8560226109437932765320) (lf 828752501791981604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114718383) (lf 711654507528044572)))) (node (node (node (node (lf 1138823) (lf 954852741669879836) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 1080980469271134236) (lf 3020201997) (lf 3020201997)) (node (lf 14966907023) (lf 1130531060959739942) (lf 14966907023) (lf 14966907023)) (lf 16577880275)) (node (node (lf 9731940491) (lf 864786790262095907) (lf 9731940491) (lf 9731940491)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 8560036922513145774088) (lf 6510288969) (lf 6510288969)) (lf 14093884494345342271550)) (node (node (lf 46731190509573) (lf 1008922871206674499) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362575925) (lf 8265042170506912530496) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 108863999754296) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260741)) (node (node (lf 999886538786652302) (lf 9371765723749927010320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 1130504671472320532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 1153040264211398712) (lf 16175145191) (lf 16175145191)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 783713199668355102) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 7822203200455068467230) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 1130517868833275972) (lf 14027399313) (lf 14027399313)) (lf 2023543)) (node (node (lf 17043571204107) (lf 900827139937992756) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 7379517380278345973806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 8560262102494514708488) (lf 1827027) (lf 1827027)) (lf 3227907)) (node (node (lf 1237015) (lf 6346382602065745772560) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1144046260975550548) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 127557308317776) (lf 1990887) (lf 1990887)) (lf 3359063)) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 16845684774) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 1153035867104346182) (lf 7315742765) (lf 7315742765)) (lf 878288798419763216))) (node (node (node (lf 9597689991) (lf 131951998820382) (lf 9597689991) (lf 9597689991)) (node (lf 532527) (lf 1080969474288910366) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 972891879123910736) (lf 16309182611) (lf 16309182611)) (lf 16577896633)) (node (node (lf 10671480967) (lf 954863187500105782) (lf 10671480967) (lf 10671480967)) (node (lf 4362543157) (lf 9371900848231422787630) (lf 4362543157) (lf 4362543157)) (node (lf 1810645) (lf 7969732111551181389844) (lf 1810645) (lf 1810645)) (lf 3293463)) (node (node (lf 14563860617) (lf 7822131135164449013776) (lf 14563860617) (lf 14563860617)) (node (lf 12819292319) (lf 891797947497889800) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 7969822192339821985828) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 319525) (lf 1080958479038251036) (lf 319525) (lf 319525)) (node (lf 128107132035271) (lf 15838961772) (lf 128107132035271) (lf 128107132035271)) (lf 16175194347) (lf 954842291477176336))) (node (node (node (lf 13490069641) (lf 900814488306475052) (lf 13490069641) (lf 13490069641)) (node (lf 8929043885775664726162) (lf 1080959579623637036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 78074452492296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153056760913527000)) (node (node (lf 936828446616682632) (lf 1008913531800387648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548467) (lf 1080987067951611956) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 101166076067876) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 1269899) (lf 7822203192758487072784) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 16845471756) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 8560118003799113007142) (lf 7986864231) (lf 7986864231)) (lf 3244399)) (node (node (lf 466953) (lf 9371756723147742019612) (lf 466953) (lf 466953)) (node (lf 1486246156182241290) (lf 891802896575283236) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 132507192107217) (lf 783715955829489692))))) (node (node (node (node (node (lf 548869) (lf 878300893853155356) (lf 548869) (lf 548869)) (node (lf 3154485291) (lf 9371765730346996776988) (lf 3154485291) (lf 3154485291)) (node (lf 15906414733) (lf 1062939682415673380) (lf 15906414733) (lf 15906414733)) (lf 132507057856721)) (node (node (lf 11476770955) (lf 954870334929666092) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 7822230229749414133804) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973270551) (lf 114358336749576) (lf 5973270551) (lf 5973270551)) (lf 2089211)) (node (node (lf 1204243) (lf 1144019866924638272) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 127554355527716) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 121506572181645) (lf 7084360451406527102992) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1130531059214909452) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 7969930279830390702118) (lf 16577798375) (lf 16577798375)) (lf 3195253))) (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855843971214) (lf 882806692436803640) (lf 130855843971214) (lf 130855843971214)) (lf 7852679221)) (node (node (lf 95117487743109) (lf 1008901980485607470) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 1080973873275011116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777877) (lf 7674728314962298044424) (lf 1777877) (lf 1777877)) (lf 9408965512754617893054)) (node (node (lf 14295408787) (lf 1144030862041055299) (lf 14295408787) (lf 14295408787)) (node (lf 4094074909) (lf 9371900858127027437632) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 108864805060676) (lf 843843) (lf 843843)) (lf 3293511)) (node (node (lf 303139) (lf 9371810759746200797200) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 10403102742) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 7674737355146901635140) (lf 15638241481) (lf 15638241481)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 819741998096760862) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 7379508364282998194206) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 936857584546742342) (lf 16174948553) (lf 16174948553)) (lf 13798732086116386390070)) (node (node (lf 96216999387275) (lf 131953475354659) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669479) (lf 7379562416274619760686) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967398977690) (lf 1153055654153191432) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3514795)) (node (node (lf 10256632915856606773254) (lf 7379400270195359711248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 1130485978969063432) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 17181638744) (lf 1925283) (lf 1925283)) (lf 3391835)) (node (node (lf 8412526040113556504708) (lf 7379409283991684235292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 16845930564) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 1153055658313941062) (lf 15906726061) (lf 15906726061)) (lf 878297594512916496))) (node (node (node (lf 11208351879) (lf 1144001175226966046) (lf 11208351879) (lf 11208351879)) (node (lf 4362444817) (lf 9371846796239801221150) (lf 4362444817) (lf 4362444817)) (node (lf 48933972254741) (lf 1130531064315183192) (lf 48933972254741) (lf 48933972254741)) (lf 16577798329)) (node (node (lf 1140973581) (lf 131953610481718) (lf 1140973581) (lf 1140973581)) (node (lf 12953526455) (lf 1080963978207084596) (lf 12953526455) (lf 12953526455)) (node (lf 8523620447) (lf 1153022669609173012) (lf 8523620447) (lf 8523620447)) (lf 3522845)) (node (node (lf 101165137297544) (lf 6641602564839673528336) (lf 101165137297544) (lf 101165137297544)) (node (lf 9371810785588483047582) (lf 1044920334828765192) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 1153029267752779812) (lf 16443613413) (lf 16443613413)) (lf 3342691)) (node (node (lf 319497) (lf 7379481341585722294300) (lf 319497) (lf 319497)) (node (lf 128106595131529) (lf 16510050422) (lf 128106595131529) (lf 128106595131529)) (lf 17114734831) (lf 1008913528579162128)))) (node (node (node (node (lf 548883) (lf 864776894657355804) (lf 548883) (lf 548883)) (node (lf 11745452171) (lf 1080969474154692636) (lf 11745452171) (lf 11745452171)) (node (lf 129756332327052) (lf 828753601303609382) (lf 129756332327052) (lf 129756332327052)) (lf 1085498367919587536)) (node (node (lf 15944059559947) (lf 131952939393068) (lf 15944059559947) (lf 15944059559947)) (node (lf 93089501971846011145191444) (lf 7084369473998944649260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856315781190) (lf 17180983304) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 208914994790492)) (node (node (lf 12013707411) (lf 1008916274136809539) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 8265042165009354391606) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 17181212708) (lf 141302345490641) (lf 141302345490641)) (lf 3440961)) (node (node (lf 990895282651873420) (lf 1080962876279521296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 747682759824424974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1153055656166457382) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 872488965) (lf 131954482839580) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 8264916051025648255006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 1130522266074546232) (lf 53331750363153) (lf 53331750363153)) (lf 13724904574675183108148)) (node (node (lf 11611021453) (lf 1144021519413788718) (lf 11611021453) (lf 11611021453)) (node (lf 65424767508519) (lf 9371900847131911159852) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777865) (lf 7674737322161552801800) (lf 1777865) (lf 1777865)) (lf 141304358904001)) (node (node (lf 12147925125) (lf 131956428505155) (lf 12147925125) (lf 12147925125)) (node (lf 499741) (lf 1080980472223924296) (lf 499741) (lf 499741)) (node (lf 548899) (lf 135253084520516) (lf 548899) (lf 548899)) (lf 3244363)) (node (node (lf 1351843) (lf 9371846788543219826704) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 1130504671606538262) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 7969930296323065118788) (lf 7449976939) (lf 7449976939)) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 878307491057238046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071952929991475342) (lf 9371756724247253647390) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948497) (lf 1044943975603830854) (lf 16174948497) (lf 16174948497)) (lf 17114783927)) (node (node (lf 96217938927759) (lf 1144013272338382900) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 9371810776238875213870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1153030365653811212) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 12282224791) (lf 9371648630159615164432) (lf 12282224791) (lf 12282224791)) (node (lf 8523341871) (lf 1130493675550572552) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 17181884534) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 13959913552) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 8707908156658962727000) (lf 15906676909) (lf 15906676909)) (lf 819744752043212816))) (node (node (node (lf 13356032135) (lf 810742494416699427) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 1144046257351671838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 140754334449752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248985273)) (node (node (lf 1140957193) (lf 900825483422752832) (lf 1140957193) (lf 1140957193)) (node (lf 1515701) (lf 1080969475765305396) (lf 1515701) (lf 1515701)) (node (lf 8523603999) (lf 1153055654958497812) (lf 8523603999) (lf 8523603999)) (lf 3490079)) (node (node (lf 118759605059720) (lf 7822194185559232315408) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115624304824) (lf 1130537656016338952) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 8560262117887677497380) (lf 16443547813) (lf 16443547813)) (lf 3178861)) (node (node (lf 7046750217) (lf 9371729701549977747484) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 2097403) (lf 128107668906121) (lf 128107668906121)) (lf 16040943791) (lf 1144003925214478352)))) (node (node (node (node (lf 1204357) (lf 900805692213452828) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 1080973872201269276) (lf 3020251149) (lf 3020251149)) (node (lf 14027382927) (lf 1130517866820010022) (lf 14027382927) (lf 14027382927)) (lf 1990771)) (node (node (lf 9887652990688889487364) (lf 1144021519279570988) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 9371765739143089799212) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (lf 1711431637323710524)) (node (node (lf 1220629) (lf 1144024264971190339) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 1080987068085829686) (lf 2056347) (lf 2056347)) (node (lf 141302345441489) (lf 127554489745446) (lf 141302345441489) (lf 141302345441489)) (lf 3178821)) (node (node (lf 10551960982613777399830) (lf 7822239221555506102288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490495621) (lf 1130531059349127182) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 1153030368606601272) (lf 15503777959) (lf 15503777959)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 6715398556030482104350) (lf 3154468903) (lf 3154468903)) (node (lf 1974481) (lf 891820488761327684) (lf 1974481) (lf 1974481)) (lf 16443547829)) (node (node (lf 11611119757) (lf 864790095440904244) (lf 11611119757) (lf 11611119757)) (node (lf 65424633159703) (lf 8264952088618760306734) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 7969930263337716285448) (lf 1810643) (lf 1810643)) (lf 1157564758318907584)) (node (node (lf 117110136348821) (lf 139654084190334) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 1144046260170244168) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 127556637229126) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 1351717) (lf 1080987065535692816) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 11007123492) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 1153040265016705092) (lf 16040943787) (lf 16040943787)) (lf 878287698908119056))) (node (node (node (lf 2617368583) (lf 954870333990141982) (lf 2617368583) (lf 2617368583)) (node (lf 385069) (lf 7379562407478526738462) (lf 385069) (lf 385069)) (node (lf 696403) (lf 1130537660177088582) (lf 696403) (lf 696403)) (lf 1144050111280365750)) (node (node (lf 10671480971) (lf 864791188510081078) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558581) (lf 9371846805035894243374) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 127553281785876) (lf 15101305045) (lf 15101305045)) (lf 3277077)) (node (node (lf 10134659209) (lf 6715326490739862650896) (lf 10134659209) (lf 10134659209)) (node (lf 12953575583) (lf 1130504670667014152) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 8781397866791225835556) (lf 7852630117) (lf 7852630117)) (lf 3490145)) (node (node (lf 1035923583015338118) (lf 7379472334386467536924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 16846094424) (lf 128106595147973) (lf 128106595147973)) (lf 69826438291503) (lf 900809545336029200))) (node (node (node (lf 13490004103) (lf 864785697394393132) (lf 13490004103) (lf 13490004103)) (node (lf 12282388627) (lf 7379481350381815316524) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 140754334580840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248886969)) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 516123) (lf 9371846808334429126708) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 1153011674626949142) (lf 2089183) (lf 2089183)) (lf 3375413)) (node (node (lf 1286299) (lf 6641611572038928285712) (lf 1286299) (lf 1286299)) (node (lf 140750441922744) (lf 140754333794312) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 1153049058962374692) (lf 7449944167) (lf 7449944167)) (lf 3309933)) (node (node (lf 3825508361) (lf 7822230220953321111580) (lf 3825508361) (lf 3825508361)) (node (lf 8560262138234951729288) (lf 1130504672546062372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9372026984762366017710) (lf 878288799225069596)))) (node (node (node (node (lf 1204359) (lf 954848888547205148) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 9371900838335818137628) (lf 7315234853) (lf 7315234853)) (node (lf 16040648847) (lf 1062940781927301158) (lf 16040648847) (lf 16040648847)) (lf 16577880243)) (node (node (lf 95118293049483) (lf 864786796906020910) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 1080969475228434476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 1153012773199069192) (lf 53332287332425) (lf 53332287332425)) (lf 9445881521099734106334)) (node (node (lf 46732801187861) (lf 1008922877850550356) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 1080973874617188416) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564909264) (lf 118759604551736) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293509)) (node (node (lf 999903581552459926) (lf 7379562399781945344016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1130512368053829652) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 1153049060304551992) (lf 132506789404873) (lf 132506789404873)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 878297595452440606) (lf 11074084997) (lf 11074084997)) (node (lf 7449468943) (lf 1080959578684112926) (lf 7449468943) (lf 7449468943)) (node (lf 16175079633) (lf 972885282054144068) (lf 16175079633) (lf 16175079633)) (lf 8523800691)) (node (node (lf 25840603766799) (lf 954862087988478004) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104703966975552176150) (lf 7822239238048180518958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 1153040260990173192) (lf 2056415) (lf 2056415)) (lf 3260675)) (node (node (lf 30238650327059) (lf 6420169578360718196752) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592311) (lf 1144046261780856928) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 130855843250256) (lf 1892547) (lf 1892547)) (lf 3408215)) (node (node (lf 810742502000967812) (lf 6420178592157042720796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 12349300792) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 8560262136579375169606) (lf 7315693613) (lf 7315693613)) (lf 774698303698001936))) (node (node (node (lf 10134560903) (lf 131952335372318) (lf 10134560903) (lf 10134560903)) (node (lf 385041) (lf 9371810767442782191646) (lf 385041) (lf 385041)) (node (lf 1089987672217763986) (lf 1130522267685158992) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 17249001705)) (node (node (lf 11745222791) (lf 954863182198366262) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 1080987067548958766) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 9002749779680795328532) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 14564139159) (lf 8264852992934283558928) (lf 14564139159) (lf 14564139159)) (node (lf 17114325175) (lf 1130512367248523272) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 8560118002699601379364) (lf 15906709733) (lf 15906709733)) (lf 3195235)) (node (node (lf 3825524773) (lf 9371720694350722990108) (lf 3825524773) (lf 3825524773)) (node (lf 114912455614601) (lf 15973179502) (lf 114912455614601) (lf 114912455614601)) (lf 132507192090799) (lf 954852740864573456))) (node (node (node (lf 900799099506311300) (lf 900827139401121836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 90169080578056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153056760913395896)) (node (node (lf 936828446616682632) (lf 131954280759331) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548459) (lf 9371954894725486215220) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 107763145932836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424567)) (node (node (lf 1286173) (lf 8264925050528321617936) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 9002839861568947552294) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 860217) (lf 7084369465202851627036) (lf 860217) (lf 860217)) (node (lf 15906513093) (lf 1130512369127571492) (lf 15906513093) (lf 15906513093)) (lf 141303419363561) (lf 878297595318222876))))) (node (node (node (node (node (lf 155655) (lf 819744752848519196) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 7379562406379015110684) (lf 11745468587) (lf 11745468587)) (node (lf 15906611341) (lf 1130533259848810532) (lf 15906611341) (lf 15906611341)) (lf 141303419347153)) (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986683927) (lf 118756383326216) (lf 7986683927) (lf 7986683927)) (lf 2056435)) (node (node (lf 1543675923) (lf 1144021520621748288) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 1080969475899523126) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098192) (lf 129753378816036) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 7379508356586416799760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1153040263003439142) (lf 15638257863) (lf 15638257863)) (lf 3228021))) (node (node (node (lf 1597579) (lf 131951864602652) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 7084324430306089467934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783577230) (lf 1130511270958104632) (lf 130856783577230) (lf 130856783577230)) (lf 7852564565)) (node (node (lf 9731940485) (lf 131953073610798) (lf 9731940485) (lf 9731940485)) (node (lf 9002857885867424645268) (lf 9371846803936382615596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 7969876220142187741192) (lf 15101272265) (lf 15101272265)) (lf 17249067249)) (node (node (lf 10537312389) (lf 1144030866671910996) (lf 10537312389) (lf 10537312389)) (node (lf 499765) (lf 1080987068756918336) (lf 499765) (lf 499765)) (node (lf 942187) (lf 114362363281476) (lf 942187) (lf 942187)) (lf 3457353)) (node (node (lf 319523) (lf 7822320286348798918672) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 16845553686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145161) (lf 7969885260326791331908) (lf 16175145161) (lf 16175145161)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 878301993499017246) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 7822230222052832739358) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 1130517868967493702) (lf 14027399313) (lf 14027399313)) (lf 17114783987)) (node (node (lf 9731956875) (lf 131953476263988) (lf 9731956875) (lf 9731956875)) (node (lf 135801968320663) (lf 7822284274044454305838) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 114358605185036) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 10671546515) (lf 7822122127965194256400) (lf 10671546515) (lf 10671546515)) (node (lf 4228309023) (lf 10402988040) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 134155988795496) (lf 1990851) (lf 1990851)) (lf 3440987)) (node (node (lf 1368103) (lf 7822131141761518780444) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 13288128539) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 8560262142076933308496) (lf 16175177957) (lf 16175177957)) (lf 810727102260609040))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 532497) (lf 1080980469405351966) (lf 532497) (lf 532497)) (node (lf 64327403610133) (lf 1130537661385048152) (lf 64327403610133) (lf 64327403610133)) (lf 16577667257)) (node (node (lf 1140973577) (lf 131954483052598) (lf 1140973577) (lf 1140973577)) (node (lf 1515703) (lf 7379562419573154644020) (lf 1515703) (lf 1515703)) (node (lf 6510338079) (lf 1153029266679037972) (lf 6510338079) (lf 6510338079)) (lf 3359007)) (node (node (lf 118757323341960) (lf 6715389541134645952528) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581121) (lf 1130531058946473992) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 7969885242734605287460) (lf 15906676933) (lf 15906676933)) (lf 3178857)) (node (node (lf 860199) (lf 7822203199355556839452) (lf 860199) (lf 860199)) (node (lf 128107668971721) (lf 16846340214) (lf 128107668971721) (lf 128107668971721)) (lf 140203907735727) (lf 131952335257616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749122306076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 9371810766343270563868) (lf 15772016811) (lf 15772016811)) (node (lf 129757137731724) (lf 1130504672680280102) (lf 129757137731724) (lf 129757137731724)) (lf 1153054011731837136)) (node (node (lf 24740957888523) (lf 131954482970668) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568025198314593337380) (lf 7822239236948668891180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996333166321254422) (lf 6125057697579801018376) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 208914994790460)) (node (node (lf 14161191059) (lf 1008916280780783688) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 1080973873946099766) (lf 2056371) (lf 2056371)) (node (lf 123709890961617) (lf 101166210285606) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 9371756716550672252944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 828747553117241358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 7969876246530466807864) (lf 16040911015) (lf 16040911015)) (lf 3309943))) (node (node (node (lf 4630585349) (lf 1144003926019784732) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1080958479172468766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184723389874192) (lf 1044936279022436408) (lf 184723389874192) (lf 184723389874192)) (lf 16443662549)) (node (node (lf 95118293049477) (lf 819754099167117364) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508503) (lf 1080987067414741036) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 7969885227341442498568) (lf 778333) (lf 778333)) (lf 17248952545)) (node (node (lf 14295408773) (lf 131956429316192) (lf 14295408773) (lf 14295408773)) (node (lf 12953559221) (lf 9371900862525073948744) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 17181474884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293515)) (node (node (lf 1368227) (lf 8265096187314162008080) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1130522263792844822) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 8560226106682844512324) (lf 7315742795) (lf 7315742795)) (lf 98966985793588))) (node (node (node (lf 1105927) (lf 900806791725080606) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 7084369466302363254814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353737) (lf 1130531063107223622) (lf 132506252353737) (lf 132506252353737)) (lf 16577781943)) (node (node (lf 10671497359) (lf 1144021519816441908) (lf 10671497359) (lf 10671497359)) (node (lf 9076626847213796245654) (lf 7822320302841473335342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761941) (lf 90169483231246) (lf 761941) (lf 761941)) (lf 3211535)) (node (node (lf 12282159239) (lf 6346391609265000529936) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 747682759421771784) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 6789149506826970382372) (lf 7315726437) (lf 7315726437)) (lf 3375457)) (node (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 16846028880) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994218402152620) (lf 1153049062452035672) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 819734301515366416))) (node (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 6641611587432091074604) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 1130533264412213352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443580633)) (node (node (lf 5435957261) (lf 900827140743299136) (lf 5435957261) (lf 5435957261)) (node (lf 1581241) (lf 9371810779537410097204) (lf 1581241) (lf 1581241)) (node (lf 1843423) (lf 90170020102166) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 118759605043336) (lf 8264916043329066860560) (lf 118759605043336) (lf 118759605043336)) (node (lf 1153027620231151800) (lf 1107970729612066824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 9002983975657512042532) (lf 15369543845) (lf 15369543845)) (lf 3195245)) (node (node (lf 466981) (lf 6715425576528734748700) (lf 466981) (lf 466981)) (node (lf 8560262142083443769540) (lf 747687708499165220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17114718439) (lf 1144021517400522768)))) (node (node (node (node (lf 1335429) (lf 900827138327379996) (lf 1335429) (lf 1335429)) (node (lf 7315234859) (lf 9371846795140289593372) (lf 7315234859) (lf 7315234859)) (node (lf 16040845521) (lf 1130522264866586662) (lf 16040845521) (lf 16040845521)) (lf 7986913395)) (node (node (lf 86321394720907) (lf 819750800632234030) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 7379562415175108132908) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 1153011673687425032) (lf 6510288981) (lf 6510288981)) (lf 1720444884563509310)) (node (node (lf 29139004465171) (lf 1144024269602144328) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 1144046258962284598) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1013431976714764496) (lf 17181229094) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195205)) (node (node (lf 10551960982613777399822) (lf 8264961079325340647440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15369674949) (lf 1071941932995690510) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 7969930289725995352120) (lf 1908841) (lf 1908841)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 774706001822973982) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 7084333437505344225310) (lf 7449468971) (lf 7449468971)) (node (lf 1712273) (lf 1130512371275055172) (lf 1712273) (lf 1712273)) (lf 16443416757)) (node (node (lf 6346382602072256233604) (lf 864790088998453300) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93694038668630720082395158) (lf 1080962878292787246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 8560226073697495678984) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 117110136283269) (lf 139654084452478) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 1080987070099095636) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 17181491270) (lf 1876131) (lf 1876131)) (lf 3424597)) (node (node (lf 3557138469) (lf 9371954874934276915216) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453641) (lf 16845668388) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764565946538) (lf 7969930297422576746566) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 734173610343907344))) (node (node (node (lf 4764852231) (lf 1008895937332641822) (lf 4764852231) (lf 4764852231)) (node (lf 4362461229) (lf 7822284265248361283614) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 140750776483867) (lf 16309199059) (lf 16309199059)) (lf 17249001717)) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 8265096203806836424750) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 17181081620) (lf 1843421) (lf 1843421)) (lf 3293461)) (node (node (lf 14563860629) (lf 7084261372214724771856) (lf 14563860629) (lf 14563860629)) (node (lf 17114341567) (lf 882790748243132424) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 9002758795676143108132) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 1035927981061849222) (lf 7822194192156302082076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 15570526312) (lf 110514274869385) (lf 110514274869385)) (lf 1648378493627318318) (lf 900799095143686160))) (node (node (node (lf 9731907717) (lf 864785690951942188) (lf 9731907717) (lf 9731907717)) (node (lf 16308953267) (lf 7822203208151649861676) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 76974940848136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17248755897)) (node (node (lf 114908697043081) (lf 1008911880586788928) (lf 114908697043081) (lf 114908697043081)) (node (lf 11584834534455200006170) (lf 1080980470881746996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826975) (lf 1153035863883120662) (lf 1826975) (lf 1826975)) (lf 3424565)) (node (node (lf 1302683) (lf 6715398548333900709904) (lf 1302683) (lf 1302683)) (node (lf 140750441906360) (lf 698136016963354636) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1153055656032239652) (lf 7047274567) (lf 7047274567)) (lf 3162479)) (node (node (lf 7046897701) (lf 8264952078723155656732) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443769480) (lf 882795697320525860) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192107241) (lf 774708756574732316)))) (node (node (node (node (lf 1335431) (lf 954870333855924252) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 1080987066340999196) (lf 7315234829) (lf 7315234829)) (node (lf 16040845455) (lf 1071947981182058534) (lf 16040845455) (lf 16040845455)) (lf 9224480056519836713138)) (node (node (lf 10537246859) (lf 878307492130979886) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 9371810775139363586092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272277) (lf 8560117987306438590472) (lf 15101272277) (lf 15101272277)) (lf 9445881521099734106302)) (node (node (lf 10182981059645083369476) (lf 131955623100451) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575901) (lf 9371846814931498893376) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214430691536) (lf 127555697705016) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3162439)) (node (node (lf 999903581552459918) (lf 7822284257551779889168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736542807803314182) (lf 972862741596012564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 1153051259327840312) (lf 15638257865) (lf 15638257865)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 810737553727979550) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 9371729702649489375262) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206673) (lf 1130522266879852612) (lf 15101206673) (lf 15101206673)) (lf 69826975260727)) (node (node (lf 25840603750411) (lf 1008905283517022260) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 8264961095818015064110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 1153049057083326472) (lf 1826971) (lf 1826971)) (lf 3318163)) (node (node (lf 2080563219) (lf 6641530507245635469328) (lf 2080563219) (lf 2080563219)) (node (lf 4362592303) (lf 1130480481410842632) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 17181573200) (lf 1892515) (lf 1892515)) (lf 3424599)) (node (node (lf 1026919682631049378) (lf 6641539521041959993372) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852101) (lf 16845832248) (lf 48933703852101) (lf 48933703852101)) (node (lf 1639370194860933164) (lf 1153040265150922822) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 774708755769425936))) (node (node (node (lf 11208302727) (lf 131951999082526) (lf 11208302727) (lf 11208302727)) (node (lf 4362461201) (lf 7822320294045380313118) (lf 4362461201) (lf 4362461201)) (node (lf 1744981) (lf 1130531063778312272) (lf 1744981) (lf 1744981)) (lf 17249001689)) (node (node (lf 11745353871) (lf 954870335600754742) (lf 11745353871) (lf 11745353871)) (node (lf 12416639157) (lf 9371954891426951331886) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 6789149498030877360148) (lf 1810589) (lf 1810589)) (lf 3391773)) (node (node (lf 12416360585) (lf 1080950781651435536) (lf 12416360585) (lf 12416360585)) (node (lf 12819226783) (lf 1130517864806744072) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1153022670682914852) (lf 16443580645) (lf 16443580645)) (lf 3228003)) (node (node (lf 2617548809) (lf 6641611578635998052380) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147913) (lf 16846274670) (lf 128106595147913) (lf 128106595147913)) (lf 140203907735783) (lf 954842291477438480))) (node (node (node (lf 1006739467) (lf 954857684640038947) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 6715425585324827770924) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 91268592222216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1108019664322756792)) (node (node (lf 114358941237388) (lf 131954281570368) (lf 114358941237388) (lf 114358941237388)) (node (lf 1548443) (lf 1144046258828066868) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517712) (lf 108862657576996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 10478164998020038606868) (lf 1080959577744588816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 747682759690207244) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1153022670817132582) (lf 7986798663) (lf 7986798663)) (lf 3342703)) (node (node (lf 860169) (lf 7379517370382741323804) (lf 860169) (lf 860169)) (node (lf 14027366541) (lf 972867689868099620) (lf 14027366541) (lf 14027366541)) (lf 132507192074449) (lf 810733698323603484))))) (node (node (node (node (node (lf 548871) (lf 819740898585133084) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 7822284264148849655836) (lf 11611234443) (lf 11611234443)) (node (lf 129757137731780) (lf 1107975678689460260) (lf 129757137731780) (lf 129757137731780)) (lf 141303419314385)) (node (node (lf 765696608578928779) (lf 1008900880973979692) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 64325255864341) (lf 1080962878158569516) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986634775) (lf 127552476479496) (lf 7986634775) (lf 7986634775)) (lf 2056427)) (node (node (lf 3422724115) (lf 954873077803057219) (lf 3422724115) (lf 3422724115)) (node (lf 2056383) (lf 9371810780636921724982) (lf 2056383) (lf 2056383)) (node (lf 123710025179345) (lf 134151425392676) (lf 123710025179345) (lf 123710025179345)) (lf 3375425)) (node (node (lf 990878240020267148) (lf 7822230214356251344912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910847266882) (lf 10403037198) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 9003056034351061729318) (lf 15638257831) (lf 15638257831)) (lf 3277173))) (node (node (node (lf 1335443) (lf 131952335355932) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674276) (lf 7379472335485979164702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783495310) (lf 1130512370469748792) (lf 130856783495310) (lf 130856783495310)) (lf 7852564533)) (node (node (lf 95118293082253) (lf 131954482987054) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 8560172030501967134728) (lf 15101272265) (lf 15101272265)) (lf 17249067233)) (node (node (lf 12147990677) (lf 131956428505123) (lf 12147990677) (lf 12147990677)) (node (lf 4094009373) (lf 9371954901322555981888) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 118760409858116) (lf 876611) (lf 876611)) (lf 3162443)) (node (node (lf 352291) (lf 8265042144118633463824) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 738675561106538518) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 8560181070686570725444) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 864780749256523806) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 8264952079822667284510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16175079633) (lf 972886381565771846) (lf 16175079633) (lf 16175079633)) (lf 16577880247)) (node (node (lf 87420906365063) (lf 131954483036212) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 8265006131814288850990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 127552744914956) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 12282159251) (lf 8264843985735028801552) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 16845438984) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 17181769832) (lf 1990819) (lf 1990819)) (lf 3490139)) (node (node (lf 3691372583) (lf 1080950782456741916) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 13288824902) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 1153040265822011472) (lf 132507057823917) (lf 132507057823917)) (lf 878300893047848976))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 9371900839435329765406) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1130538760896692312) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321)) (node (node (lf 44531361898505) (lf 1144014371850010678) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953526453) (lf 7822284277342989189172) (lf 12953526453) (lf 12953526453)) (node (lf 1040479) (lf 1153030366190682132) (lf 1040479) (lf 1040479)) (lf 3408159)) (node (node (lf 118759605059732) (lf 7084324422609508073488) (lf 118759605059732) (lf 118759605059732)) (node (lf 1441187619047702584) (lf 1130533257969762312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 8560181053094384680996) (lf 15906676901) (lf 15906676901)) (lf 3211625)) (node (node (lf 3825524745) (lf 8264925057125391384604) (lf 3825524745) (lf 3825524745)) (node (lf 119311039013001) (lf 2097179) (lf 119311039013001) (lf 119311039013001)) (lf 16175194287) (lf 131951059558416)))) (node (node (node (node (lf 1106053) (lf 864776894858919964) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 7822320292945868685340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129757137633420) (lf 1130511269750145062) (lf 129757137633420) (lf 129757137633420)) (lf 1153054011731804368)) (node (node (lf 24740957921293) (lf 1144008874291871788) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856315781142) (lf 6789140484234552836104) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 208914994659388)) (node (node (lf 14161207443) (lf 131954817695811) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 8265096208204882935862) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 107763280150566) (lf 141302345474265) (lf 141302345474265)) (lf 3522881)) (node (node (lf 10551816850382935736334) (lf 7084369458605781860368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14295834821) (lf 1130512367651176462) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 1153029269094957112) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 1144000075715338268) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 9371720695450234617886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712329) (lf 1130531062167699512) (lf 1712329) (lf 1712329)) (lf 16443662517)) (node (node (lf 10537246853) (lf 878301994975412276) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 1144046258291195948) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955020955674) (lf 8560181037701221892104) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 17248952513)) (node (node (lf 14295670933) (lf 1144037461594194016) (lf 14295670933) (lf 14295670933)) (node (lf 12953559213) (lf 1080987069293789256) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 114362497499206) (lf 1892581) (lf 1892581)) (lf 3211601)) (node (node (lf 1400995) (lf 1080980468465827856) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1130531059885998102) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 1153035866970128452) (lf 7449960523) (lf 7449960523)) (lf 734172510832263184))) (node (node (node (lf 4764803079) (lf 900827138461597726) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 7822239229252087496734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178546321) (lf 1130533262130511942) (lf 132505178546321) (lf 132505178546321)) (lf 140204310421687)) (node (node (lf 11745239183) (lf 864791188308672547) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 8265042160611307880494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 114358739402766) (lf 6241820701) (lf 6241820701)) (lf 3244303)) (node (node (lf 100615985488007) (lf 6420178585559972954128) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 1130494775062216712) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 7969741127546529169444) (lf 7852597349) (lf 7852597349)) (lf 3408225)) (node (node (lf 819750800901554310) (lf 6715389547731715719196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485877828) (lf 14496235547) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 1153055659521900632) (lf 1957999) (lf 1957999)) (lf 864780748316999696))) (node (node (node (lf 4899086345) (lf 810742495423397932) (lf 4899086345) (lf 4899086345)) (node (lf 12148170899) (lf 6715398563727063498796) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1130534363923857512) (lf 134704738771141) (lf 134704738771141)) (lf 16443580601)) (node (node (lf 5435957257) (lf 954868679756480547) (lf 5435957257) (lf 5435957257)) (node (lf 516157) (lf 7822320306140008218676) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 127553416003606) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 237595) (lf 1080958478232944656) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 1130538755527983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1153040262869221412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244397)) (node (node (lf 303113) (lf 7084360458003596869660) (lf 303113) (lf 303113)) (node (lf 7969930299079227113608) (lf 1130494776941264932) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040911023) (lf 734173611149213724)))) (node (node (node (node (lf 1597573) (lf 954848888546943004) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 8265096193911231774748) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040730767) (lf 1044926383417786406) (lf 16040730767) (lf 16040730767)) (lf 16577896691)) (node (node (lf 95117487743115) (lf 878301994572759086) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 7822284272944942678060) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 6789149491433807593480) (lf 5973385289) (lf 5973385289)) (lf 1720444884026638398)) (node (node (lf 46731190509587) (lf 1008922875703066708) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548349) (lf 7822320312737077985344) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 107764488110136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227973)) (node (node (lf 855771350710796430) (lf 1080963975791165456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295801989) (lf 1130534357884059662) (lf 14295801989) (lf 14295801989)) (node (lf 1621353597059760200) (lf 1153035866164822072) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 878296495940796446) (lf 9463472261) (lf 9463472261)) (node (lf 3154436111) (lf 7379481342685233922078) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 936856485035114564) (lf 16174948553) (lf 16174948553)) (lf 1103514964915290292)) (node (node (lf 1171471) (lf 900818892459933748) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 7084369475098456277038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1153035862943596552) (lf 1810587) (lf 1810587)) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 5829873768000938803216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 9371954912317672259668) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 118761215164496) (lf 1925351) (lf 1925351)) (lf 3539285)) (node (node (lf 99517413499013) (lf 1144046256412147728) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 11141341222) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 8560226107782356140102) (lf 1941613) (lf 1941613)) (lf 711647910458277904))) (node (node (node (lf 4765048839) (lf 1008893184392585246) (lf 4765048839) (lf 4765048839)) (node (lf 3154485265) (lf 8265006123018195828766) (lf 3154485265) (lf 3154485265)) (node (lf 14295916691) (lf 140754334302278) (lf 14295916691) (lf 14295916691)) (lf 16577896681)) (node (node (lf 96217938911367) (lf 900827140072210486) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543159) (lf 1080980470479093806) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 6125057704176870785044) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 12416376969) (lf 7379409277394614468624) (lf 12416376969) (lf 12416376969)) (node (lf 12819292335) (lf 1130511267736879112) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1153012775078117412) (lf 7852564549) (lf 7852564549)) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 16846225512) (lf 119311039013063) (lf 119311039013063)) (lf 140203907735787) (lf 900827137522073616))) (node (node (node (lf 13490004101) (lf 878307491996762156) (lf 13490004101) (lf 13490004101)) (node (lf 16308920467) (lf 8264925065921484406828) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 1152998479547695112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 15638143161)) (node (node (lf 79724123619464) (lf 1008911876090257472) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564861) (lf 9371900851529957670964) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 91270471270436) (lf 17114587295) (lf 17114587295)) (lf 3359031)) (node (node (lf 1269907) (lf 7084333429808762830864) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 10403020812) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1153056755543883812) (lf 7047274535) (lf 7047274535)) (lf 3211631)) (node (node (lf 7046733833) (lf 1080962877084827676) (lf 7046733833) (lf 7046733833)) (node (lf 8560262142083443753096) (lf 1130511269615927332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419363565) (lf 878296495806578716)))) (node (node (node (node (lf 1597575) (lf 1008895937198424092) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 1144046257217454108) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783577286) (lf 1130538757541249062) (lf 130856783577286) (lf 130856783577286)) (lf 2007157)) (node (node (lf 11610988683) (lf 900827139535339566) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 7822320301741961707564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 1153022668803866632) (lf 14564368585) (lf 14564368585)) (lf 9445881521099733975230)) (node (node (lf 10537312403) (lf 131955623100483) (lf 10537312403) (lf 10537312403)) (node (lf 532541) (lf 8265096213702441074752) (lf 532541) (lf 532541)) (node (lf 827459) (lf 134152767569976) (lf 827459) (lf 827459)) (lf 3211591)) (node (node (lf 8191210140077751713934) (lf 8265006115321614434320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 1130522263658627092) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 9076897063737167347768) (lf 16175145189) (lf 16175145189)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 810734798842003486) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 6715425577628246376478) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948497) (lf 1044942876092203076) (lf 16174948497) (lf 16174948497)) (lf 8523800679)) (node (node (lf 9961448974183116652550) (lf 1008905279020490804) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 1080963977804431406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056403) (lf 1153051256106614792) (lf 2056403) (lf 2056403)) (lf 3416479)) (node (node (lf 30238650327047) (lf 6715317483540607893520) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592287) (lf 1130481580922486792) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 127557845188696) (lf 1990891) (lf 1990891)) (lf 3490135)) (node (node (lf 1026915284114751620) (lf 6715326497336932417564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 13153894427) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177963) (lf 1153051260267364422) (lf 16175177963) (lf 16175177963)) (lf 878296495001272336))) (node (node (node (lf 13355786375) (lf 131954482855966) (lf 13355786375) (lf 13355786375)) (node (lf 532525) (lf 8265042151815214858270) (lf 532525) (lf 532525)) (node (lf 64327135158293) (lf 1130534362313244752) (lf 64327135158293) (lf 64327135158293)) (lf 17249001657)) (node (node (lf 6420178585566483398790) (lf 1008906378532118582) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 1144046258425413678) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 9002758786880050085908) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 14563844233) (lf 9371657637358869921808) (lf 14563844233) (lf 14563844233)) (node (lf 17114325167) (lf 972862740790706184) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 7305793448880598712356) (lf 15638241477) (lf 15638241477)) (lf 3260771)) (node (node (lf 7046750245) (lf 6715398554930970476572) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906181) (lf 16375513115) (lf 128107668906181) (lf 128107668906181)) (lf 16175194343) (lf 1008895936393117712))) (node (node (node (lf 5033287691) (lf 954857689941966892) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864371) (lf 7084360466799689891884) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986683987) (lf 101164197019656) (lf 7986683987) (lf 7986683987)) (lf 1153056760108089528)) (node (node (lf 114358941237384) (lf 131954280783936) (lf 114358941237384) (lf 114358941237384)) (node (lf 2056381) (lf 7379562420672666271798) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348696) (lf 114360215797796) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)) (node (node (lf 10478164998020038606860) (lf 9371729694952907980816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 1130512367516958732) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 7969876236634862157862) (lf 6912794663) (lf 6912794663)) (lf 3482023)) (node (node (lf 7046897673) (lf 7822239228152575868956) (lf 7046897673) (lf 7046897673)) (node (lf 15906513037) (lf 1044925283906158628) (lf 15906513037) (lf 15906513037)) (lf 141303419363537) (lf 810737553593761820))))))
set_option maxRecDepth 524288 in
private def p27290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9aa1fcc78b07f11cc63c587308e031e4c38046c98f261b2237fc7910dfd1ad63c886b48a5b1d8c29647458ec214b23a1c75f0a591d063ae852c895f1d24257472d8e8a12ba395c741095d1ca63a384ae8e4f1d0c25743f98e560fe2380c72907f11bfe39383f88de31cb41fc42f58e020bd235dc6ff05e909ae378826a801b1aec00646b98d72003235ac6b500193ab60b98eb29d2f01547564e7f89ae39fa747c1ab1d1d39f63428e7c8aff1a0c74b405780ae15fa703c3511c0d392e2c38e4a822305dc088461d8d0a1872107c1af041d1a6e341869a8d3f1a0c34f46a18d061a820e8c1ad03a106160b98184830f05cc0c3418d82e606320e1c1ab038507060d581c0837b06ac0de41bf835606fa2dac6870b690e961c083a484f306c413c445b8706116a0ddc1ab037506660ba8198833f05d40cf419782ea065a6f5c32b1bd538d60338e349d7f13cc75f4ebd8b1e3af2160c067058139863418e609c4701ac7114ed586120c0c1644ed3828a00a2117c5950cf908a611482fb045d3b462f3860a9d9f044c0b3446f806611ba766c0cf01f93b2e25884209beb0d5c6fa46e18dc20bd43aa87009d93017475346ef8e0a1bba71ac1ad058a38d2161c1ad058616440e84ec789ea107a753c1ad1d4d1cce3cc873288df0ddc2a8846e9d8b13cc261438b86ee0e2a761c57507393b0606a80289d4f16447534ebf8be2393275ec38100d20e923adc5d50a5a1ddc3c9875a9d77136423b4e5389c6394a3b6c7930ed93ae62ab84670c551de63c587789d6f08742aa8eb087bf157c23883de8dfb1e8c37e82f49c3f118c019811c88fb06b470f447988f212cc23e439986fe0e6275ac0bf054a1c82759c4db030d3ac62d585bc9d5f14ec29e80289d5b15ec1ce4eab809e0e72754c6450a912e5e3c9875b0a5907560d681d48e372e5c38d4ea7858607521efc37f07bd3a9636e86e69d4700b475043df808e0f7a160c58705810f7e1ef83988ed30d8427b819a8e471c8c2cb874b0ed13a861bb855708c20e2a735c38107aa39aa237c46307150b3e2b4846f1cd90b361668301059d1b3e1aa8e04854b1e2c36742a1854a0be41504e9f82e2138c1a686951bba064a70fc06b1c3d3a7609484db08ed3a6e21d8e9989da146274bc4f30bc61a6a712c35f1c493a5618f832914fd1b5632586d49d273a4c74a8d0303e6347274ac1f703fe33e2749cc8718fe07d463d4e91835601040dd444d889a1294356851a9d1f15b40e14e8d810202d2745c0d300513a261ab82c69d0f020406f410f82ea043c2614e2986a238a228ec4b1083d146e28e84b10a351c0e17a87110e053a1615c8e838f4e1bee3c786fa833b0d740ce418b82e6062a740c3510be539fe27885149cfb115430e47838f261e0a73dc1af040e00a273cc35106d539de00e85488aff15fc1cec37907391e1e3bd87869ceb09b418a4e73835a16342a44e7188d239be3cd87358f1e1cd2736c37f07c239ae01e83988f2f1524342861909851afe3cb86bf0e9e13fa734c31d06cd0e261bb83888e3b1e4438e4e679cce344c0ec8d029ccf07c4732c1e519ed1a36192868c9cc713b428a4085840a021406f4e6189ee0d84350475986b21d6272fc4d9071e102272ec5a50886184272dc3550d061914354869e9cb31d4c3aa870c833705d40cd448f891e1b043744e5782de13fc232817c86eb06ac01d856b052e07021b9c37505ee0dca72ac6830c8a1a7c25c861c9ca71404728c6971c9f1e843a64e4d86be1a8a725c5610b4d074e0d681d2858306b41604e49835a164c0e942c18582075236ac35b0d391af635e86d49c8f06b42c381d29c8b13642064e438c6a19f2720c26d05911a8e34186a2839f06b40e74e3f86fe06ac02480289c7b136426147758f221dd25cbc6bd0f112e565cb8b95098538ee3a5871a810f05e40434e2d8826104412646c58dda140436287568dcb38b43724e398b9e093271bc74d0a01075e34181d70b1a16443514e358b220752719c1ad03ad38c606e824c9c5f0cdc0c44e2d8f461d32715c123025a00a2714c2050499062626d81889c4f136423a419d89ea05d406e819c9c3305cc70c4e258d0613cc2f886a09c4706b42c981d68e2f1c5c365c78b0d95388608e87190da71dec369476f8f161dba38ac7930e29387e2c981d49c3b1dbc3c587168e731e8c39c4e1b8dba1d3a39fcde30e9d1cf63aa873e8d831b0439e4e1989ba0cc40c54e17865e38026eac4dd1ba91a76341869c9c2b1c543c987669c2716c42e64e118dea1e3c3cd4e0f840a0922706c6c30f39382e04485b71c0104d609a839708f938263d087949c0f0cbc1b54e0585ce376a701c1af03620c52700c205045537be6f783669bff1c2436ec7990db9043e087819a9bfb0e0c2614dfb88a6123a6fcc0b1036e08b26fbc1130c3e11da6fac26d1be7081419983149be305bc268817c9bdf378c3844ded866a049c6e94deb89a21a3a6f4c12f02d91d660ba814b03351c3e362870e8d6f1adc3ac852c9bcf04240144de582ea06726f1c7990f2d37863838ddf8f461b926eec7a90dd71d5437547a18f461e826edc32d06d5376619982269baf1e843d187069bab05cc059833703151b0e36186e0831305cc09481889ba705cc0c4450582de132c18e817c8a0705c4272833f032512b628284ad0a0537462da830f0985) (q (ReplayFast.packedGroup 6 0x82c1264fb986fe101a7dbc3590296065a0a7c359029e065a7dac4cb1f493ece2658fa51c3613fa7d8c4cb1f4a3ebe70d85009f5b06547d5c6e509fd3ea63d08ddf069a3e2c0ca85cf016e109a7d3c43308493e96193808f02fd3e8e27184e514b532d66d68cb5075e36da7d0c64b06b613cc34f4f9f824e0a82127c4350811092e127830304953ab60948eac9e7f0cd479f4f998bca3e627cec12908e93b5676a82489f371c3c2574f9986be1a827cbc7a70d293e5605481868de71bdc3794f93886214527bec2ed1ef93e461968f889f1f018c0e74f8d88fa108a39ac7350f353e2e1a684eb0d2d3cfe09381848c37044c79f461986a2381222dc61908b5042e30d810a9c7302dc71c4f8985d20dba7c3c56703793e16325869e9f071abc7894f818d5238927bfc43501f93df6198836e9ef702a470c4f7989ae3a6a7bbc43f01fd3dd6134828f8c520a3a7b8c43f1ee13dce35285e50da93dc62f380cf08491cd639a846a9edf072c74445c18b8e17042a44f6d8c3e37aa7b5c3410d293a6e3568e9a887712a4356843b0a3533ee1a78cfa8eff0bb43bf4f69864a18a43474f65866e029c0c2811f024a01c473d8f4a8147028c7b24f67840a033c2f8835f04993d9604b80289ec703140434f6184da0a7a7afc4091ebb15941cc4f5b8c7204e41664e839d061a527acc12f08ed0a3e192828f0d1d3d5e37d86e89eab16340e84f5389da10ec28a4f518f421a5a7a7c45702211cde37187369e9b0bb41b54f4b814e06141158225024a3d262b381c09e8f0cac2688f458b6e1a427a1c127053d3d061978f269e7f187c14f4f3d838e0ada79dc6af1d330bb41b9443d887a3a6279cc12f053d3cde03180289e6b1ac425484ed0a2d3cce1aa86a906e13cc627887589e5f0d3434a8e119bba0652147ce11051d3cb618482269c53173c55f80b71c513cae18182269e531ca43d444698e6a11a2793c35106e13c961a8824c9e47190434a4f218236060239ec73d0f513c7e053818a9bb70d3c16d8dda9e3b01140dd4f1b82723c6631c82ca9e2f15840de4f1589ae062a789c34f05c20dba6f3c561007606fa5fdc3dd17f509e60308de68217042c13c4d0980c634221c5c46707151d8e03187629e2317f42d34f0f808206fa786c3d107313c2e2b581bc9e0715b47814f01808a3c02784c0450ad60a640e04f078e76122a782c3d10e953c0e02483989e03158477fc29503811a4e3cf86928ab315641c44efd84da0b2a77dc6b51df31b1c0494ef78ad6070277ac4ab00f53bce136835705953bc61998e009ddf02ac2054ee9807601747744eed8ac206fa775c05b00f53ba62c385611dc707540e981c11bea06fa75ac56d03813a862b681be9d2f00ec0dd4e3380be0f7403d4e15807a0f8c03d4d65824e0cd426e8dd28e431724305439d8a3a1022152c39d054a1c82684c2431a071634719476384861d8a67ec105028533ee170836a800300046664793869e0db23b2c4ff0e4e1d3a02ac0551d2e08ec75a472384da0a6a2d9c59103a5157613a8e7c8a9f08342a443eb897210921f0c1110051083e3b38596800333f402a80010aba083c2a78ec9074e340468483eb07c215f46818cfb073a1544391454f841e157467c8d0107d61e4a107c55d19fa0e6c249820f070a0fb468584810cb63422107c20f0aba33ec1f18d02841f33f402a855d074e15d41ce871d0eca083c2ae83a70aea165c2a78d651a0d083e0fd8cf8810716cc041820e99fb3a8470a8cfc9d4333f4000847d03f60b9467c4e158aba0f7468147319c2a165a152c7310859015e1a983708003333467b8cff01d23b8c2ae83a71cce0fac1f18cfb1a02015402b82370e420a9405f80010e3e1c5475081e119f219bc68347178aaa01f4018821d01261c5c1c44ee38aba399c1ee8cfc9ccb0bec0c54ced8e561b6a3d1c4f71bc90e2e2ab838a8d731ae405f455d9dc639942ae87a319fa33b424486611a111e8e0b087a29dcf0cc46e94ee586a6065a771c55d1cae399602f874b0e9239946814ee1806e01ea76fc05d00f53b760a089969db709cc0884ed989ba061a35cc2a50d713b5e26c84089d670b941664e5799fa34042418cec9ba333dc67c81e91a05359e2b2840c9a9f35646b581e91a9d35963358d0a97f7017c3a44bf997f22fec2614d5f89ea0662668c5f50b4d1e8e3c98cf88f33162c1d2455d8aba055c67c478b842609f435d46178d02185c33f455d80b633fc0ac81530f261d242118ecb0f161e442c0855d0b4e17ec685455d99a23404168855f0aba33ec23a82a11a0e118c1438aee8f2707ec6814791897210823c7c35705911e2e68083b119f9025604a80288eff1ac41b9477b89e237923a9c7531aca0ecc6b547638b1a074a3b0c7611aca0ea46b04761877a0ec46af475f8d5e0dca3aec4f506c237923aac6d300191d4e1e483b11acd1d2e2c983a48e9316141d247478996395a0ebc1ad03ad1c463438dd0826b136409a417d82de05f20c7c171031d06560b8819482ff05bc0bf418182de06021c3c377070d0e361bb838c832705c40c9419182e206420e4c1a5039111be1e1846e8ddb1c4437646e38e221b8a394c7550e511c163aa87528da31c1436846f18e961bc236cc74b0db11c963bf87248deb1e3c37a47278f321c9a35dc7990d751cae3d1872a8def1e8c37b426b8ef6) (ReplayFast.packedGroup 6 0x742c181d10bf201ac03183050bea0f742178420860b2d24111802d0af62d140e885f900c601ac77641d18cc600760e8857b1692088c5a2802d00ce17e400e802d00d212f4030842683a307442bd8b450b0e17e43398b6c83a32d24111802d001e156c0e0857b168a2d44339801d05be2db4187830500c609340e84b518ab62d24111802d001e070400f857b168a06ac18783050616130416585f900c6074412685b10a9218bc30e45f983c617e2111c04104452d262bd8b71169215ec0f68b5916a12dc60f78bf10ce630225acc67316e11c6e38d8eb88cdf15ec5a242238ace088c0df457b973a2edc02e8b59005a15ec3374b9d96b207845dd4b5982c22e745ac8ea717461d2c5d34ba3835a055c0b0817702f201dc014838117462f1c2418bd097ab0b940ea4b5997aa2fec5ac4bd596b2198c0b08ba7978e2f442408be2973b016402e805f16b212f45ce457b844615ea5cec01d084d145625285148cef19dc14f4b8781ea3b825c2c29508ed2dee275819496ef1344195869096db078c6104b639bc20d9a5afc06b1c912d665ea81e5176d1d560f181fd182d17e60fc8c0a803b007400f85810bf11c7e2ad858119a11c5e3aa811c87bb156c2d3406d805a2ddc07180eb170e01645a2402d80da00b40d581ad1f9100b6016871700760f740f88bb28e2f0f740bc8177005214cc0f281f103f62e145d98bb71776070416e81d487bb2f54036c3dd005a01b418784bd060a156c30183e90b4e16042c385850492300c21343dd896e00b41ee81ad0e3d1c461c0841e8cdf2ecc0f68bba87bb00b40368c230cde2ff47e4855b0e220f742d3860117d119be38b866f08362f1a38bc30f05fa308c112806d097a2d6429a8543084a1c5c7e44b59805a12dc38fc40902ee05e41bf803d005119be1cd8c2317fa3f2403685b105fa0c3c61182250ab61c5a2bdc03b1fa100b60168177096e05e45ac857b183a2d222bdc57b005a12f420f82fd061e06cc112806d187e00b4337855b0e3d2d660f7802d187e15ec33784bd096e13045af8bf9169a2d645f84b5f805a308a5acc2c11d4e2e9c2448c068e3f16c438bc5f50b9919be5b18177096e05e40f78c1d17fd15ee61f8bd5005a12dc204857b07a61d2a2fcc55b061613042d885490cde198c30e457b805a05dc25b8179183a2d321ecc1f9185900b661f8bd500da156c301802d0af60f645ac85a707ca2d7c2408b6d0cb62dc22bdc5850b0615ec3388b708af72db45ac848116bd00b601685f9097a15ec2c284268af700b42fc806d0c06156c77683d987b2169a016c2fd061e1c5c112806d0c0617e4182802d074e392c1248b7a805b05e40bb82fd061e1c5c1128e3f0bf22f04016857b0e3e1c540fc8bbb0cde19dc7808b9d17c115ee5ed8413178e15ec7554eed897a109a757c97d13423a8e12a896e973b0e2c7518b9c97e307bc0fc8bf08e2f01b42ad86030b9a14dc38b45f980da16c42fc8eaf1dda156c2e64eed987e2f52757cc3f17aa160403685f905fa0c3c11285670e2d30fe0fe8b44984705dc25b8179183b38fc2044bfd897a107a02ac07d01c601525fac5b11ce52e5621c810097170dfc1c083f2970b05dc0bc8eae8e2f10bc2d34711897a16042c2841e8433180c2d3406d80da2f620dec07d01c6024a036c21900da2e2c5a2406d96ee1c4410c806d037a2e1438b81fd082e2e4238bc1fd0e2e30fc0248b8d83de2ffa38bc0eb075e1c5a5c2c41103fa312a0dec4b7081901b60f781bd00da2e145a641bd83f21c442c080eb04320bf4187822b02ee05e43b181d303aa2e5471f8f17037a176c72582df074e2e3438b8c22972b2fc41608ea7174e301c33b848517f906f600b82fd061601142b08f171ce606f45aac62f053d06f618584c11d4e06f2388c4b7043212f42608711061e0c1460e824916aa07bc0fe81f9172a103a1c4c7731c760e220dec1bd0c392e5600a8017061613040248bff1dda2fc25aac30f060a307412484b7097a13043888219002a005c1858b9517ea0e145aa81f103da2d8c5a88eed8b0e157c75385490cde18725fac4b7081d2e2e25b8b8a96ab2d54024803d16912d565aa803b17e930765c28b95183a2d245a681fd03a6161c5ff4c1d972a2e145a681ef03e2074c2c38b62983713947d64c0382f205d47e64b95896e08645c5c03d081d2e1625b817902ee38fc2074b7d887e182a10cc2fd061e08ac7e8821896eb0e04213421998360bf4187822b02ee0c1425b8179081a103c1bf8029035a09245bd8b7d1f8e08645ba8b848433086410e8c0296fb2df411d823718392df625e84b709822e2c11c8b9496f705e40ba843501bd2dd65be8b7516f608dc10d8fc698370bf4187822b18363f4c7e58177096e05e4776821d1fa23f247ea8029111617f42064fd5897a0e0444685fd08413f460bb81791fa13f4e25b841708193bb65be81d903ca2dec7768b809fa306fc0d5853300513f3e19f8366969b3f3c0ec81ef16993f3e5f681e316913f267e481f103ca2fb27e4cbff03b2305a60dcfcb02ee05e460d8fc9005206ac0ec8c029f9312dc7e44fcd81e6037a7e5c177096e05e40d680291f930dfc2074fc782ee05e44348867005106f614b81bc9f8b16fc2e285489f8715942b184729f8313246f786908e171bec3854fbf88860e4c1fb4fbd89c605bc26587269f77))) (q (q (ReplayFast.packedGroup 6 0x994199836b1f3940868208c9a8267136c09946c989e61a6c36486a099ef13a41a68c030282408263ecc7d03e6079c67b4c7d98fa076c63d4d139a2607a40f38c869a27344c0ff8c7ca0ab052c82a8b70a0b3044c0b450579afa326c0f98d56a05f13d40cd902f1bc94156165859103a6018c0cb505384da192c164500f8656403a15dc6fb0575414601b8224a09f0374123406d9bea37cc0bc806d016200a26eec205048e383c05b85cf1bba2dea826c05d03a9380e3428e029a0701746814ddd9bba3e2a825c4650d1d41262308d8e9bc3081471845c78b8e3782718c35d1c611dd63ba876aa0873d5482150478166411626e840ca087388c7c78422a08332540ef8cbca06b1a947f85029a0523e2a805c26d201637d43429034a07f1db42de503d84de042414d503b863e1a3a718c5e71c6140e631c8c0aa06f0c041378e8b1bc940a62e79028a06b09b46fa83570d0e3922819c635025e0a82818c5a507e940be0a28e8aa05b172411442f19cc2175c17841d786c213dc0eb502b8c7215fa7f8c5e31fe140a605b8fa6a04f01640308164a04b3b7c3d5502382720b1a810cddd03253c6e6058f1b0325406e27a85e72035407e259840ea03b04bc1378ff4a03703747d34fcd83623f3280cc20506be17942bd8fc10b22383a803c341200d38e67c58e3916f5405e3d28c02a02b38345a250139bc61b742688b450d2202242db8ef0a02312c42064fd38be23f4a807cde30dba0ccc268861b168a1a447fdc3091ff5403634382090629402e19981b90c660a72804c5cf08493d0e2758f42a00f1e543cf900597fe3b7a801c12706663ff2117c639045d3f562d28fd49da705247694fff89ea3ffa800c05900f53ffe74584249ffb02cc0c24ffb811216dc1154ff9837218cc1504ff78d4a1b527fac1451e9d3a2e06c8e8a9fe71a942bf4ff189e61a82775c16d1dd6059a7f7c4d10d213fb613386fc9d830d240ca40db81b63b026f9c17704de37ca7f5c4d106563f9c0be4fdb81ae3f6a7f4c1b702560a82755c0bb06923aaa7f3ce0d1bd53f962218720845b0ccc2e381b904593f8e30d86e69fc313dc3ac4e1d9c3a16f23d1c14b033d075e0eb80630f453f7e2c68fdd80ce074a2a7c30905f60c3c2a74fdb81a200a27ecc12100512226138861c8e371c6c0194885910a22242a44fd7925224b42a44e5584e218bc72a4fd5895619f27e9c35f1e3e081406e819f1c6a09427e6c26f0051380e1998df31c0609c42a44755865213443aa8e4e8ca304bc791464f8ca2193a7e0c2491f8209327e5c04307ed153e701854f06293f2612e826314ed3f1e0208e8c9f83018c0ea4f9d84b62b1a7b4c6a516d93d9613883149eb30dfc1c083ec9e8702ec0ca4e3f8282063a151ce3f05453cde10485489e5f09945924f2d80ba073a791c38f094211e278fc4f706c21a8a327c64f0a913c5e26c8ea09e0b1a947124f01885e102a776c64b1d7d3b8619d8dee9dbf1c3c1b34eb989423e72755c4e903293aa62178e5e9d4f0cdc059822a9d4708242da4ea1871e101a747c141031b13a40c94133866604cc059818c9cef04bc23c4e4f89a23e922b7c3910add39262a4864d039a0b2271fc30904591936323864d0a9137ee2ec85df0a91378619981b9040a089a106c20d0b69176e2ed85e10a91359e5f88f6487b30fa41ec4cd1863e3f025fcc4db17f12e762708b9c98b309747514c4b89d63cba60bc3351e8509ae0d4826a87f30dec1fc470186f61c02378c37b0de11bfe1bd86fe981713ac60b4c03868e302a5c6c4ed18052d262518b8c968b0cac5a4469b89e61a6a2acc4d51689130602f84c0806b00d42ac438b899a3da2019c0330715311e19b8f1e988701a4782477b86a61dea61fc3310311067e27a819e986f0124750474b80d61d2a619c0491d1d30b618f84c90d1e308e27587951bbe1e84610c195183b08ec7c54c17869a1a5230dc32b09a21b746f1817d0c3637aa605c4e71e453026323864d1f89301e277835b0d3d300e218842497ff13ac6ef87a103260ab434a419f86ba03740cf4bfd89c613fa5fcc1330c6a11da5facd6708112fc60538f3e97c71d3427f4be181523ab25edc64b05952f6627084cb09fd2f462f286a51cc1123e24781928e2f01f40178716977713d45dbc0cd1bc92e9e27f8ba39c9e1a525cec4951bf52e4627b83610d3d2e3625884b9170318d47ac4b7182960d641634b6d8bc639825acc249049a020479b4b5186663cb414e4b4989a205fa34dc5ed0c921a6a5a2c43108191d56371879f0d2117e62fc84248d9b13740c546c98bd2152234ec32b02fd19be219840c8bf33a1c032841e8b630d544cd835f04b62b0a2bdc35f0bca1a722b1c6491d510bc61b084f71cc21a7c2ee8ea8857b158c5fa42bb857a0bc415d44c187b62e1a1eec3d300d61d221ecc5871dbe112c2d34305860a311c62183bd18650c161828c3b076230da182c3ab07523162161cbc117a20eac5e341d1803e39da016c73f0d2100ae5ec801d803a19bc3aa81d1044600b4035801d0cde0744111802d0eaa018c01541d183fa2e32015c66f097a109c2d8801d061613043aa81d103fa07bc6258b9117fe013c0728567044600b45c0801f001e00ac03e8e73038206fc14b82110c3a0b0c11880bf0d9a1b240de41d183fa0f6200ec57b097a2d24111802d168a) (ReplayFast.packedGroup 6 0x45068a08a7104c225da8a3c265228d45762e48433208d456e8ae826522b545764a7825912a9456e12d8a348d9b02a43665159946a094c5125157a2ae288412e894ca2af0954131894ea2ab139419f91538a021b940ca5151944a09844aa514f85ae28ca8a6c34918353cf61a18f3ca29709648a4c25f14413eb6272833f1f59451e12c825f12c14516270848aa2870ca4538514184b6094c4b3513f89b6311a89ed0db1d4a3a3a89dc01b001e04da867c62d219d44e605584351c8944de1ac8bbaa26b03343ae510b986e3e1c748840a9fdf0cac36e8de3168a3fbc044910a976f13d41a98bb6a2673824348513184d2444a897c14d03960b32896ce911e3a0612895cc330386159c203512989b611d2893c0ad024a0612892c0210036037a7abc269068a3d5a790c323099e3c82796c1cf1e5a019c0b151238212065a88cc4dd024a4462890c6351e71447e0a08e84a13b00dc0b14ffd866e3ff2797c06d15f23cbc84e832f05da3c4c69082d516251a661a386989e870d2c7a150e986ae43a288ecf871d2230cc85e511b836a342a88cc0af030d445e0a58166a22b0c7c34850779d1641dc01447978b1e1e5a889c20306421aea753c33100ad1c2e2e48ea6856f09a419d90d70e160ada888d0e30dcd437e67c8df1a1be37c2887c1590335443632586a2a21716dc114464f89e6152432785ed0d4544267058708a1cf0d4419790e6851b09a4146510789621092812c3412049441622c861ca20743fc34b4e399bbe1e8471c469989ce1a62880d0db1c1a0e2a87fc32b0f4a1eac76fd0e31dbd3d361a98f4ca1fb09cc16550fb8f2a1b6c1918df1050237aa87cc2170df943de01b8168a1eb16142a446f786b6192c354869e831f1bdc6ef82b5031e071405b8246a1c70cac871508f8112423a742c3470c823a1460150eb8ace43aa879c1cb048d43c611390ef808243b62b081c09cfb18b473e50eb80760702874cddf0f423c6c1848e38a1cf081470587a50dce38e2872c5b70815438e36e8de31be243861438dea9f83179c7e050df851237aa86ec6310d01436e19184cf023605f2147c4d102360a3a86cc70921af0cec1b34e0b8656134436e8de31c1538e61a68e389d1f0d147474e0b968a382c34850d58b06194a75ac6dd02f933761448cdc8dbf012475a428b8dbe1bd41454f57828213a415c8f570325434e8698ae105b22c0a869c2d505ae2ba2868c35106d9433e3188548a19b0b546be469389a20cac3498b44a197010477b5075a0ea3472864c38306fe11ca863c041007e0a6a848d0910e0d431614f80450539430e012801701694306275834d03252ffe1a68bfe96f70d345bd50bf886e166c1cf83f0a17b136420750b389560fda47ad0a700760a6a036c06d05d223d4036c06d216523d647a90bb865a39e223ec47d04a142e606e8420833f13dc06e819f0be23afc2128427085e3af285bc20b013a021a85ac6391fa942ce1328261153142c62e780b704953e367c6824aa15f0e3c7135025a04a1a5a856c20b010d42ae0d781ad04913eee06d8fbaa1533d5c15a4e119f160d342758e10a14f0a6c84581be8d33190434c50a584da18cc3178e488bdf17ac2f78548a147427c74650a1a0e2019c1234fbb84963eec0e5802885630d1c2758c0b0562064a7b2c6851ec9427e01f8041054142761308aaca0e341c4126509b8bc6109284cc17309ba37f2787d08b1e1e0a6a78dc4eb069a377c3d08f1a9f0b0d6c7c2508b853615ac14f503789ea40da7e4cfc921150bd637582f4a12f085c35d5095986e102a849c0bb189542463d08c0aa11f16dc846c4331c891aae1aa86aaa1172b1c844c25715313e463548f90a10f12ac2d286809d0f3a1c0078e8ca10b13cc2f18fa6a1070d4c6f2508189b2101a83fc6330c5e37ea83ecb5f084541ee27a8fa6a0d313d43ac4fe78d861ea2727cfe71c9d40c61a98e048d271b8c3494c97886e40c2646cc97191a07d464c4ff1897e12d423a46ab8d563fc2689cd1320d231fa399c73308d541e66ff8366891f114c274848e88fb11f421350778292357a83ac1df1a1941ce02c805d048d41c62f781d5048d3dbe0a68f6e9f3b09947ce4f2b9e560db2836c35306dd01b6132806d11ea0d441af835d1baa2c945048b2714ae13ac1ab8b03067217247788089168a1b6c6ef8141032541a60fe81e31af1413e7458d5ea0830cac6f85013873e108a47ac2651f3a0ba447a4fc18866183247ac75f11e9380e31788889a2b17042da854891eb096c56d42bd838e3452036c2eb209e099483488f511f2410415e86831c06072c0364e03a08208148278fc1057b410415e85e7208209948348b2720da295c1a684eb040a41c412642bda0d20994593906d14ae13ac1a6904f11f2410410283330d662fa4839824d0b9e16342f58f8b1c061e9429881b92026089c50482bd1f3d41ce52b9071816e065437390131baa2822827c26520d24104707907120820814827507194ae17c46ee8b26a0df34541558d20997b32f40f88c94a0db06748204fc18be23afc2c88fc09c07380c739506b875a32aa834c2e920d137761a68ddca0270cac80950699c0e4102833c26d058d41061328f9d05d24102098c333026202b40c250658f2a418e3d08c02a0c3044482fc4b9033541767458196a0b72d4c0fd8b64810b0214743822aa083)) (q (ReplayFast.packedGroup 6 0x2ddc04490e49d7b410475281929d7309b416e8f389d0713d43ac893e9cd3442c728c1b519fd1cd61c586290e69391e191817c80c7018c7234e3f86961592701c2df20a5136e26d8eb89a2b0d1471f4ccf82463fd206ac0d5215917ae13b9104861f17ac10642fd861e00ac2db82fd04552d668558b58985b13ac7d445d9866e3d2a149c34b1859020e0418043087e3452041c043087e333c0414291868e2ada072c31d01c9020e021843f0202176407f80cf05be19cc7c780830446399a041c5d9008610fc35780ff019e0b7c7c786a506c619cc06481010c16020c7338293052230dc0208fd1062a12d420345d9808610fc2ec8d1581560402667c0cd01fd308e61188ab229a2192611cc7f069a0d2c41d4b51867a308a2ecc5d916a131fe2718e5109fd2d46021843f01fe03240808c7f199e3454300840307ee2d4268ac60b192f166464b4c7f808610fc0808c7f0c02345263fc043087e040421180c9019e182c2cf86671c8e427c0df8c7d98fa31fc0f78cf89bd30e040d68e829ab70ca43474ccf999e1804021843f020234561118e92999f010c21f86710c15310e193817e8bb317ec8b185d88fa729346018a5a805b00b427f45d99eee010a1a1c499092a242214cc8d7122a33dc42741ff85d640ca072d07902fd021626484fe80870a642fb85ff0bce010c35790472281010e35282990bee17fc2f385cf03fe124c02180850d5e039444486750cba132427f874d0e9e1e841a185d912963e2c49b45d984da1b745a2861b01120bdc206840b059639046218eca8687222427f874d0f421d3c2ec83430fa60fc25c5c0bb2299222627184e512bd1f4e36e8b4501120ccc11583090c350a660ff867505320214255843316a2108a2ecc94b127e33dc49b4585867e39a2200c23b16f50fd655b8cf715950b1605d8ec0853319c40ffc2eb03fe17ec2f385df02d63f7468941ff886607fc04287210666181c300829907d63eac1c085850b3e196c33388888533181c2fd842283ff10cc68a85f7199e10040b58de9010a039414c81ff0fa60b1476584071e063a4a162c3811d7a41fc33e4299880205b40218d150bb2333c0b583f517160fdc1d08d5b07220b1433e862f053239cc0ee42c5858a344a68ac0850846333c200816d02d6010c7e3816b084601a41c083eb2026356c30591651f8a30247014ccf810a17ec2118585080205ac0348c978b4a0e92372c6e50a01164e2c98548990b33dc5454c7989ca1b6c36e8ddf0e9e03a60ca80e90a0107fe6428d1b03fe34fa5a8c74b1a25100621986af22c21abc16f80851f1a4502072c0e518f203bc6674043808645a484185ff09ea021433a8421066617dc7d5838120fe10041998fab16a20a7c0dc916c880305546af4043810a45a42ff84f50842021484191690086357c034879880870ccc2fb8fab0bb217fc2fd84f502ea325c1fb83a1171641fc02182eb0cfa2d440dc8dfb0f2e09c414f840104560c0c8918e7a91132224104c549041234525d3cca5174e32e28b9c52f074945c6193817c97472e8c280516f84ae2a727aac30105ee0a720a7cf55029e074a8b6c2711bf545ae093816ca107021427a9083033a45028b4c08520f50d0e7c58697129e0d0c4a9408585d602142fd91638ec6344a7d5c1ab1f5545862f39140a2a312ac1fa4165870203ae25d841e810b0bac04284a31bd1021621980eb02ca1c8417583330c0e199c30086711fd22d440b5816d03560184090808501b60e04388c51d1f710596075843301a61c8427a82eb0c0e199c30086710e2205945a8505ba0b607e40fe8c2ea147138c2804165835606dc76981649b770c740bf47db8fb636c41d78dba9f5706bc1134e8d8fb632945d3c3ad19591f6e1dd83c71b4903ae21980ea87a345441328faa81d70bac35783d1016e1a943ed85b70c02458c6b284c91d1a124c33490a301d62e9a746cd6505d605b40b5812b1eba3a341ce8fc79d7a19f414c8e928fb70bac3058fc70b3e199c7cf82a1214604ac8b047d38fa6126c3ed4fc79e06455c7e3840aa2cf3c0c205516583563a4a8b1c0dd2281457e8af89d104ba272a8afc26322b3095c4f04e838b263f1215fc3471d060afa7f2c73f0d1d2e9e5d384e309fe1d343a78ddf1bc62dec4a6895506361a421f8c97112fe09544d143d1886e169439083d08087012402143d187a210dc2d283f1192e19d461b8e92974f257c7d689a28acb138c5d343d1886e12ac2d282eb07ee182c2b283d11fca06fc74943d1873e0e0421b801522b20f4433a865d0cd2427c2048fc5096622228acc5a51f7d455e26e84069fb30c7c7e74c8382723232052c0a50051039607280e919053eae4a6825f22a135e683a8cf88023004400780de9ab705b40b5812102a1354601c8fd8998b0b441b34c9da2964562649c1411919323e02f803b00f51b963728192991b13947d58192854700ec80041f79516263c7d989fa83e7138427f416582ca0a540b541eb82a6066a0eec1dd03e607ac0ef81f7191907ce0ee81ff03d232320f5cc8f03d635320eec2a303ba076c0f98c8c83bb35e40ee8c9c8547356c6a881e71925011e09581211d15010e1998043008e0a8a63ad15722bd03ae63a8cc501d6320a63ac0ed01de31d28b0c3990815451e13781210221419e030806320cd45068a39140a2bf289451a825712a9) (ReplayFast.packedGroup 6 0x1bbc6088b7f171e30d45cd81a500a60ddc23187168ddf0eac60781e118491ade1d3806b096a12fc2bb86df17023c0a2bbc5770d6e31241d48c5a8d6f0ef41d58c448aef30d461c83b1187901ae1d386b70aee323c21a806a8b170c4417f81bb0382159c11541c382b2057c088406b80d62f0c35b8577174200ec65883810d0e0c4c17f84bb096a0c3425f81ab0ada1b7c6348e6b0b261e5c2c5812f0d9611dc1ba81c307920902365c2cf04711ade0358cb103fa3104049ccb1035615b42c981e3183100263c087850d6e1b2c00480928aef06ac0358b570ada104e2c98b4f196207945b243fd87fa30da035c3810d0e1a140d5806b0a920e8c0d5806b0b262e841e183c7074e104c296c1e5169d104e0d583810b260c4418684bf0076323c0df824102b2057c088802901463d8a120c1e5182908e60af81c982c20a7a035cba1077e0f0c1e38385074e01345ae823902c21d2c61481e9182501362b585670aa20ddc183830d082645cc026806900d6017c5a18b4f16c22d9c5b58b3f0aee10445b485ab048207245b78665058e32fa0e4c1a50c2a0acc29686ef03912e866588bd69727069413d837706220c3425f80f301ea2e4c5c1808700a600a46a8810302222e8438b815908c6318a658c1ab0ac232c265fc6850d06163c32945938d0e1a141c0859299770eb401943fd86220bfc1fe83fb045532c63438685070243d2654c3810f2d31861dd83c7186908e611c8c3d077e316a62fcc2b076e309a11cc3c3079230e20e1c311060e092418682c918c2304c6148c5f055608e455f87211c86070a64dcc9b07660efc61a4c9b988a0eb461c4c7798ee0eb41db8c3c98ef31241e18c3498d31a1c34281ab06fe15b42a44773989a31041d78b648ee31abc17490d08d130cc40c2465792de097c4d045838072160c2d346138e121c341f3c6dd1bc61c141eec7471bd508361b08f9083b713c41a9819a83a70f9c5c3405b852e432a024c68918d232c2007c3a70072160c330865b0b4e016c00b800f002a0f7401e80490e96074c0ea86130c9a180c2fe820c8093196c2af805b07ba00f4331804903b5184e30986571b7a0ed46e3465787720f2c6dc4613997632dc1d88cb083b7415c0f381db1929145e28b8db91b520ef46de43dd80b60f7401d86610abe196c5fd81ed0ee50f761d3855f0cc2196c344877080b700e42c183a70cb6198402d83dd0cae157c30987718ee231a43a58c77078a078c6c24c7783c23602634cda9078a36f23b8c55f0cb632c40f0874b19350f7601c865b0cc2160c32b855f00b6184c1ee81f90abd0f7632d8cb10cb60f7464d81e10abd184e1d385a70d120dfc1cc845d18d20ec41dc8cc3196e0ff41fd85fd18ee32fc660821d0aa616ac2de87710f0e07b464a81ab21da06fc13d83330c5608ac3098f3698d332ec1da84331b8d1a263448cbb075e36ca344c3ab077232a202dc6610cb6016c3448d43165f0eac69645178a2e36cc1d48dc68a2f0e6c1d885168ee735a46b7468980b6198432d87731a6a1304344477380b600e42c183a70b4e195c330865b165e36a46de8dc31996155c1de84610062145c30185fd1b7e370475b8e3b0ee52cbe71980390b060e9c2d3843f00b6198432d86899a8634b41de8d3c80b7016c32d8bfb1a69016e32d86610abe016c6348c6b03c207b46c28ee91add016e1d383b10d1200e42c185a70cb6016c70a844b1a791a2632d8689090633d2344c0390b0610cc2d3455f8cb6198c690438980620e2475b45179b5e0eac6dc4289892a2f6201cd0330b3e15842d186630cae18e401c82a102260a2428b8b1b05ae2c347cf864b14262ccc1a084e70d2a1e9436e90408a2f196c330828903da358a144c5170cb6195c331855f0cc2168c2cf8d9905122cac8248da08a2f00e432b86630ac20a8432d855f0cc236640958d8f077a0eac1e28d971b26327c21a8e32851300e42b081fe8073196c33086570b3e157c819803915d60a243448479022618e416b8ae30252192c4fb8afd09ce3dac3d286dd0a0a145c57c46898cc2157c144859f0b4600e4578865b0cc6156c6cc8d8f077a0eac1e28d971b26327c26090bc8513167c01c865b0cc2198c2d185610abe2bd4144868920923662344caf515e2125c7fa42898b3e168c01c8af10cb6198432b8ce28073196c33086570cc6168c2cf855b0abe40cc01c8b1b05b20a2459586291b410a2616c8da1165e1a24823847902260a24270812914263ebc2824b2f85b23672144c517165d00e632d86610cae167c2af9033051200e483c8dcf0932145c59240398cb6195c33182d91b42196c33086630ab6168c2b0855f05b236646c79047007141e632d86610cc6168c2b0855f1ac60a146cc8d8f077a00e61d583c50071358e2af85611ade358c6b483c517f63252144c65b0cc2195c2cf903305122c843148ce3892e373a144c65b0cc2198c2cf855f2066168c2b0907905b236641de83ab078a00e432d86570cc6368201ccc9f1b2e35746c9828900be338c01c843500f541e683c8b2105b2363a83cc4971b65414e0898478a08f10a484050338cb6198c1b94e3b9c760e32809d001084d2e8e2718ba29feb07b46b74f2b865e3caa7e8c0ab0451145e26984730972145a6b4cd690756358a7e3c4d109f61cfc6f54fa985da1abc8434f4b8e9e3ce636e8de3168a)))) (q (q (ReplayFast.packedGroup 6 0x11e2026c04d1a720edc697404d87920ec4699403383e207b468e402180422f341fe80048043001436f82ff061a008402c8033059e11c40e44033800a31a4019858f08520132019c03300b2013c2ca80051c861b7a02dc32b1bde2dda019c059004200142b684b5097e0dd40194059804210a4002856d06fe1a1c3428e6b00b210a4002856d004239ac07580050ada0084736804f048200142b680211cd631a42c4804f03ca056c608404f8042001402783e317ad013e00286df1e06013c09782ff061a18d414f404f800a3c0c010856d097e0dd407981611d7500860028021009e016c049800518d231342c381e31821016e0fe804f800a00842b681ab08262d6a010c39b08521a1c002837f0d0a15b402c800518d2016c03180ef009e0014634857100420a92031c39b0852040c5b2405b83fa14b2026c58901d500ce0798476800b001421481b8800b00140108bcd03a216dc0198063009a31346208b650aaa130411c805a809b15846588b5b07d2379c0e1806b009a3142031c033000a018c62681a50ce6315a0d2c00503f2309a031ccb117ae00ce0198bcd000a2f2402dc41117b9013601d85cf0976404a019cbcd03a216dc0f380330076017c1ed8c8f00d645cc0df4033834a2f340f3857303a215340108389041e07f459e805b16d61cc42b9802100662d04079806316c20f5c026420f8b2a416a0f3c00517910746002802103ce30d46278567041e313414b8b5b0076070413d81fb184e0dd414a8c5303a22e6a14bc20f03fa3132107c5670c06083c5ad81e3182210bc725420f80760f6460881e118ae19cc61341e783560e0465881e7188231b42b385931832078c5b2803b00be0f6c6478b930381079e188830703ce07a60f28bb883cf38b45af41d18aa200cc38d87150a42083a081c58101d5001600281b880b339cc07540558b4a3d62002c055020600145b280590902120c6388baf1c6a30640f38c2f0cbe31ca081c005020606960fe8b568207015402c8493000a1a1482d81030ad63c2414b8ff10c6d040e02c80050aea008403181fd16d5018e23082c0800b01540318f0906ea2f5c081800503f62e62081c05500c60dd40d28bd6800b008402a80590076018c77b827b17ae11bc389871d0e321b4c70f80051d85018e02a8bd70206018c0e88bb903d22ef20e8c15703ca2ea20adc481183d040e241805880c70164241805900c6040c0ab84811761040e02c849300c6015433e406380b2120c71a8ec903f62eaa02cc15b00b2018c02c815b02062fac32e81fb1861056e0818be50cca040c633865f18d5040e0e8810302b60a8a160c5510b2e1d9c38a8386854712245d2410380aa318c0e8810303fa2d820e8c1d117a508e61c48b8283a30154244905b02b22e920d2c1fb1849040e61e85510afa00841ba8c650b2e1d9c38a8cbb09122e7c0a98bac81e7011477f406383f630aa02ccbd700ab01641f2805500c612042448bad03c607e460a82c11855018e02c83e500aa15843438685035616742a481d1002e43b4031866301e638d40fc81e3181903ce0fc8c2b09062eaa031c06303aa0b7c0fc8c3080c7078c60f405980b215840e1802106220c1c0318e4b04922b4412d89a880c7181c2cc856100421a1c34282ff060e06ac2a480630fae43bc175836d04ca23b202cc311020615840e1830701e2018c2c3824900b20152031c5610d0e0c4434282ff0356152410c8017045606fa02cc06303c62ee202ac5610042016411181a507d2070c11c80f317ba2e2402a8b78847306941f482a30205069602c8603085e392c5a781e116a619cc5b9405980b215841cd84bb07d2379c0e1806b0546109a081c4bb073615840e1842680d70c4417f810280b301645b7865b16e501665b9867109022d82010c05904721b7c1d38f03004201ac0d283df17922d1c1dc8bd2847300840358bc9168e0ebc5e141c38b023c420dcc4b50812088c20341a585fe12d418684bf0c6a19dc23b405980b22f5a02ecc6116b60eb45ab405980d600845e483bb168d014e3028370804301ac01d802100a643b436f8059189a017463b410381ea08aa02ec05d182205840f48c2680b3014c36f803b21da008402e8bc3075a0eac63181610205014e01080590976007c03586870d0a06ac02981b9189a15840d2854883730084035805d182207a461381610371014e010805d00a60edc1d6823905a207a417f830d182a303c0af81c284730bfc18681b902c2057c61281c3859e0a7a0dcc06b074e12d425f8c7718be3c0c1ba8b8480a7008402c84bb00d6014c5eb81a58b02109a081cc1903c230ba029c3070622008402c805d048e01c400f86870d0a06ac2a481b91c0a4502010c03b00d60e9c18882ff00420dfc299853b037e07040298b870456040c63b821918c631341d58c4082070bfc18682390cda2f5c08183ad1791040e1bf8bc280a70bfc1868577193608e43368c4d18820ea462e4021874e00ec03d831105fe0c34029810300421adc36586de80430c441d3803b00f6014c081802100d60bfc18681ab0aee057c0b081a501463c3c0dd41a580760e9c188807b00a6040c25a840882072e1c079808680a700ec1d3807b00d60c4417f8307061a12fc0d580290206070c35b8b8701e6162c13d8d510222055c0a388f520e208ac79683fb00a630ac0f08c1480a7) (q (ReplayFast.packedGroup 6 0xdfc69f83ad1a4d03be1bf80ef077234fa077c0ef074e14cc0e1801f0a760e041bf838d07521d841e081d905ca07546bf438d8a76007c67f81d903da360c5ea8d9481df0dfc1c683b501de183433983c1075233fc0f68d94878335840f68d8c81df0e9c1c68017003e03bc02443b5802e007c1d3804916fa01ea1c6c37f077201241d3853b0a66007c2d3838d076a2e1c11443b9875a07c46b043b59ad6372c10d888c871b0e346d583ad1b890e361d983a91b6103be21f807a80930dfc1c0838d076a0e9c29d85330b4e0e041bf80ef071a0ed43038048876b1f6c1dc83cd078a369a1c6c0ef076a0e3430383df07020dfc1e083ab076e329a1c6c38106fe0122077c0ef07190f7e1c0837f174d0ed61da837f07023a3465c83a70a6614ec2d343b58a6614ec1d3838107be0eac1da43df86fe0e041d3853b0a66328465283b70b4e329a1e0cca1078632ba1dac3c30b4e32ba1c6c38106fe0e346528cad075232ca1c6c38106fe0e341da83c11b490e361c0837f1b560ebc6da436d869e0db4196838b10050e1e1c0837f0b4a12ac03c83f2858713fc39f903a858313941a286e4854b16941f641a5806220aa079c35d1bc9001626a8031009a03cc21881a5000a12940fdc4311cc50016026881509ae09042a0853b07020dfc1c184ed098600145da80eb084217cc12181d91771069602680311d36135c226881482bf13547dc40f58b563872079c173102a110425e84b70a2901361c0837f009900c61c0837f01e600c4026c0f502be01341618bc7075208e20afc38117920eb41d483fb17ad01360af80f50706069402685090a1e130a026c38107be0fec02641a58706142c28884c282bf03d41c08d3507b20eac11c8d4281eb06941c0837f178634b46918bc107620e1c693403180620dfc1c08d2301e60f941fd8d29076e349c1dd8c8106fe05840fd8d16806303cc1f283fb07fa0ebc1d583ad1a7234fc64381611a3a00c404480f5168a057c36e86e319a61d3c3cf84ad1bd60a1c151403181e60ff41d683e507f60eac69f83af190e058468e8cc7006210440af815919a633bc08282a50e9e12b415187e322020b0448d42a5854a438c710838c882303cc1fe83ad07ca0fec21a8d38871b378c1528deb0aae0e321fec0f307020f941fd8d331a6a0f0c69883810cea07ec68c43fb874e14ec299838107f634bc1ba8d3487f70fec1d783ab07fa350c645800f1a9605642448cf087fb0fec1d583a70a7614cc33883751a6d0fee1d3853b0a660dfc69683751a490f96079838106fe0f641ed867107be348c1d88d2687bf0ef41d48d3087b70e041bf83db1a460ecc69443db87520efc69943d987020dfc69683a91a6903be077838106fe0f621e3c3c720d50f661ec8ca10762328a1ecc3bd075632aa077c3c501dd0dd630385a685830dd426c85410a7614cc2a2837f0582103c30f8e4f0cd222142e48f2e85830dfc1c184d908f6103c08985b7058241021ebc1a703521aea0f3c32d0ee107463f6825d120903ce07981e707ae074448d910105460f6c1ec838106fe01e41f743db895603ca1ecc1e703a20f5c48d9101054610e4079423984722f2c5e683871a7907460e880f28127169404943d781e6127c1ba43cb865a09b416d861a86eb0dfc1c18e27052e0e220f3c37509a2079c079837f0e9e1b746f18b4516ee02242db8f008713136486441a5871206941bf850b0a222f0c5e08dfc87130dfc69241d1888207421c3c50f0a1237f2167c38109ea0334210415b82b6124c26882cf0e9e07ca1bac0f30956056e214838106fe0fb42d2815a861b0d041b3415b82b610a418681d189aa0742186c5410a7614cc2a28fd685471f8c03688c082b710a41bf84e11e9610a41bf838107da134427f85a502b60a5624a892081e70a54151890d01e610a4167874f02b60a2448440f38546243426880f303cf138428040f3852a0dfc3a786dd1bc603cc8208deb0226187c23c8909054a079a167c42906fe3ce2160ce0d16ed0aae2f1841e854b1b746f1904108ce37aa151c4d50862074214bc61f02263faa14ac493041d090634184ef1bf908e62898be9052d083e10782390482213c0ba829709c22432120c4e50862243211cc38103a2135448684e509c6213c48a8ec70bc62442107c4d1047210a41078295052e243427f8fc704821d3c26c86dd1212119c82042978a26141c2868beb1bf90a5621484b7048224342898be8848313441bf838309fe3f1c3a7861f0dba4104089846708f62422107c20f047313441bf81d109aa24347a584fe841f083c48685130349083e214837f095a3f1c3a6874f0c3e377c36e8de320822d145bb8113011216dc85e8909220222e4175820f109e3a3c46b826d053e0ccc10e887a841f10a4256874f0dba0dfc6f18b770b6e2d1404490bd1212440445c82eb081e12c43a687a11a2e34b43ac865d11ae34ac60182ab122a343c78f8d090eb9079e1bf8d2683a30dfc7dc84090b6e072604481b9a02a2dda0d2c37f1a59056e1bf838309b211cc84084090c3e16dc044869282070dfc1c1834309b211cc8408e270812187c2db812901121a4c40a40f39bc61b741bf8deb2082187c089846508f22422077c38106fe0f2c1dc8da28127110c7ac406b806e3f2a031c5bd0a4a18aa02cc3311e4d01360268d3f1a6e0ecc698404f8946) (ReplayFast.packedGroup 6 0xeb469c420f841e0a8a1c4c37f071234b220bc3550905083e012841708c244d42528461095614ec299820f0b4e0f6a107c493041e205225ec0310ff5129625184bd082e124c1c084f3086a107c21085f1016e138427e874d1bbe12dc747819506920cfc44b86f71139105e25584a3004a1a0c27983c7082e426425e84e10926129427e44bd8996131c40e44a58d0613cc84c874d1bbe12f474784a5097f00c43d944bd8d06426425bc0310fe512963a68ddf09e6129475588450dee097442544a5894a19743258e25112d12960128ebf114d105e255875d096e105c2528025078e13cc1b0910f0776244225bce610cba3c7a1e3c7e9085624421ddc38106fe0f1c65a83ad0776328a252c6710cc22e42241c6a91ef900963528024878f0e041bf8da3078e36da155c37f0bfa17d48ab402589e63e641c0801f004a0aaa240ce5906cd0aae2f1842705562db406f42ab887e0aaa23dcd7503b2362a155c38109e60aaa239c35902963bf2235c635094639da208c12909461042231d0db0e6e11aa226c44d0fc6118c13288f888e33dcc80c446f86fe1374225846781521022231c2ed0ebe24b210cc4a3043111862a0853306fe1374054840f188e1732226c031104611061bf84dd0152093a209c435020110461bf838322510ff616d8792877b0cb41de43f389ba3e521efc26d06b62f6a1e6c4ab05450f2603c816c878337fc0be43bd84da0b6c14f43b784da0b6c1a782c687630d4c7c44389870234d41fd83ad1a8d0e1e1a58c7e854b2fac5f48dfc85470124299854506fe0e0c10c82a504f60a8c47683870062204426d88f30c6e18a46a44387843207ec15188f90992012447683b7054a0e041bf8383006220440b984db11e60e2c3ce8705070e169435283ed120a10a4851438787061acc161c6831d890a8e152827b03f614cc00b854506fe0e0c17682c303820a8c018882309b6246c31b86291a3e07b468342a3854a0bb415183550d523df41b7832f0a66005c13d81c10062342c0da87f68547132416182a5064a0e1c1d584e300620a8c280874f1bc60e2c347881d0c3e0e22151c38106fe0a8a1d5c03110610e1e2998017054a09ec16181c105da15141bf838309b618dc1d58387092a24921c3c2a505da14cc00b827b058607042a2838306fe136c31b83ab09c60e1c1de8629076233e40da8dd511050ef616182a507060dfc26d84c9064a0f0434743b18a66005c13d81c107020a14314885305aa23740a58e568757350468d82851a010e1e1a684e309920a543a68ddf0f42064c1a1c48518150b0e152827b03f601242998545121a0b0c61f89090c6e18a41a18d40858701241d542a580920a941d58049054a359445c42a58126069404982938a8214cc1bf842f0762455a10cc2930432231c10c804911720e1c13287c6843308641de831f00620a9416c90d706ce3f3c40483410fe63f84418421983f601241bf8383121a00c440a821909920b0c48483c58e9e378c1c543bd85260a94299854506fe0e0c26d863707790f0639f8294877b0e0c1bf84db063e0b647e78265077a1ee41c3885e877b0b6418f8367067a0d0486b83c1077a225c5e888e487830b947f08d1f0c522492152c29303f601241bf83830e12378c15283c1121a230426d838b12350f06152870d0e0a1c246f18383099240ec30f8e9d09c20a5627f82950a010a963868705006207ec024838106fe205441184c909c21404151c42907da16944154293806207ec1bf82a31046132427082930e121c346f18705207613fc30f84951cee2072149c31f05250a561a1838106fe10a4152829485470bac15183c50c3e005c7cf8533200606fa151c27b03f6012448683c105450f1618f84c920761e7c387829385260efe16b90d685870d0c0f9429385d600c41df826d078a0b0c14982650f660e1c415429384da09ec1b281fb002e05cc19a8127182e0a6c85391170c3e00845f88df50546456c14982650f850b0e175803103f601241c1890d102a13242718bf9182e0d0c30f82c2878b09b401880490a7614cc00f8017078a205448a8173066a049c34183c31dc60a6a1e2c38106fe074403c844507dd07461b2803103a209943d941d184da14ec299801f002e05cc19a8127214e0a6c0108ee31bea0f0c0e888aa87870d6c70143bf806207ec0248533002e0dfc1c188d711c2202426484db024e138446e849509fe1d3c6f1903b0c3e0efa1e0c07922d50efe7cf8ffd037d0ef686b8367068223a21dcc4e31ed50ede26e837483f713540fd43b5882e146a1d8cdd50b990eae0188814875318dc340438d90ca02ec455437580622042182c30306d50866094912883ab005c00f807a809301241c683b1060a08641fd81d4817f1df436880be843301241c683b7060a08641d3853b0a660dfc1ba8d28871b0dfc18283811a450c1602483ab07860ef41c083fb1a650866024838106fe2cbc69a41d587020dfc0ea8da70792368a0eac3b7076236b2077c4b11ba501260ea8533002e007c02483a70a7608642d3807b087e005c00f80ef0a66070429d82eb071a0ea4010838106fe0c146ca8ee303c2360a1c6c533002e14ec010801f06fe30ec6c68ee303c235fa10cc37f1a4e07541d68d3e83ab0e0469841c3877e36d2077c3811a620e9c29d853307020dfc07781c30b4e086430085168387))) (q (q (ReplayFast.packedGroup 6 0x1d3401583411bbe0094287804c81d70b9487440498092128c002844d0056143c264829480ab0154012c005004a0bba02ac049092600142268017005601541c080eb085210ac3dc84c9084602dc7d640eb874e01541c0837f086614740ea80eb080d03c62d785d50e021dda026c2a50329010e1e6804308820eaa021c02b10ca24540248493000a113400b833f094624942638c8d028223a417283af0e9e378c0e8815a805700ac10c8016805706741c4802b002e12fc12e84bc80570a8c2498005089a083c01284c903e61d343a787a11bc612ac02682ab0d6619d4334867107b6010c0ad84f50eb200ac1c58c03115d010e002844d1bda3cfc60b84b1060237940cd80f102b2010a026c005089a083c23089151bda300c258875911ad005e00b844106e9007e0658fb6802f01342268025002e083c4824017804a0dd420888f307b2212c1a6804d089a131c0b9853b0a660e0400f801719ee125446a8c8d0aca0b9409c84890c720b345e48d311a6a3b8c3388ef51d250f66012804d089a131c24a81f30e9a1e841ec404d804a07ec253804d11d90f66601906911a90dd60128374875f01541c083ae8777132c5fe8e5903490ebe27f84ad09be10a420f438989ea01541c080cd084d0e0e7d6823b18fd0bbe35982aa852b13fc249829485570f641c441a5863a0c32012c0251e760692012cdd5004906fe1a781be854b02dc0e9c0550702074a122c0a7044908e681083af03fa35ca0e9c43f084506fe16d8efc82cb37440f6907482071abc2d2867e8057249460188dc804b009421981a505da005c29981bf005614ec0818165079a169a0b2c01f002e3a4c77a82a28207009400b8533037e30fc2a28d650c6e0bb421486af1f52040c68583891a420a1445c4103802e14cc0df8d491a0e181c0f88d4481eb38e471b4035819e092a015c02b1ef60692015c43f004b0e041bf8025005601e425583ee805700ac02a837f070200d4861839c806b0094299854506fe0e0c26e84db1bda0bba012c0250a8214cc1bf84fd00aa0e0428e402b8a8214cc1bf8244804b01541c0871102ca03d42db8005089a1324081879d0e0a00940158049092600d42028dfd09be13fa0b2c05507020dfc1ce41038d222ddc19487f681eb00d484c84df06fe455c2db8239004a01242498005089a03d421583fb07b503d63df8329099200b2075c38106fe0eec30082aa804b0014226802506fe21ec48a84e309920ca4018881522ae16dc348879d0e0a132427f8493020501761988cfa80a71abc306403580aa0e040758433006a01242178910806b12ec25a80350ce20a9201ac16505fe0c1c2a08533006a014c2e6403588ce059425a8381003e005c1bf840f01e211bc01a83a700b900d6010837f006a2fdc10d888d088621ea01ac05503a615540108c6f180200d410d80f483a7007c01081f103fa074c5a5446f804230140f88c6c88cf12ec02a8b7480bb01ec02e416580aa059220ac3110a250ff6356851880ab0154002844c875f07bc0ec81f119310db625481fa85df18dc7d442cf85c2381a155cdaf1b720ebc65b4241865a0ff2111cd7303ca355a0adc8cd0716249202ac05502b60dfc16782ab09ba09048ab84090bee37240f8822319fd0b3e01882cf02b600941d584e300aa173c1bf84c91ca614041778341068e1d3c40888091bc61a442db9081103a1abc171836c859f056c02a85ff088600c41c48814848310cc0ad405586fe10a4120840722ae0154018815b004a20c421485cf07020b3c76587f307cb02dc70840f3819603ca02ac15b004a0eac262842902b6173c25f842b0062205402a85e709260e1c3fd438d865e3d32120c24107ca056c2fa85c90b6e10a401285cf07020dfc20a846f08ce1fb4264842b122a0fb42f38493071a308a233c4670f521bac3d28de302b613243488329106e1efc7a185e710d1119e271815b0b9e3e2c34b834b0bce20ea20ac8310fee1fcc2648329078f44cc7c5424182b616dc2e483e5048217dc753841509920f1c348441582b616dc2e483e5048217dc75380250f2a1e8420a8893120a095480d88aa882b056c2e784e30d2e0d041a585e711390f1e18f832910ed09060ad80250b9e20c43fb84e309920ca42f386910ff61e541a58f5082bf022407e415b82b6057c252423986fe119a0afc2390852056c120815e85271a9c28c42418b6e1354015824084730a4c11c844d041e056e2e785410a760e042f984150a0e056c284850b078e113427684d502be10842db82430a2a00ac6fe43c79056217c49a834d0996394a0adc541082a14cc1c0837f02b60f1a284c5410a6610541bf8381078f0f1c76584fd8b9a101a1e3c4150a7615042f9853306fe033c122c50909f9056e29d85410be61054283885f126a056c12282431bb9056e285882b07020dfc7658421081213b4055844d02b60f1a28ac0211826076467f45138042089a20ac4310829017602e8772882b14ec2a085f3082a0a4c214844d092612b43a68935033a0e04616885e8a230c9c10e817e8a1f138c27288648a1b008418882ff044d142e1bf84dd01661022283c38109ea42e2149c1a50526141a284c5cd22ad141e024891089fb1504299837f21861734205446789ba119a260c33106d51296107844c8907032c3ae446191720e2c48443db87b60e041bf8d251a5e) (ReplayFast.packedGroup 6 0x20b440c864f100a198c3ff82d30c5219046cf4663836206ac326c29d066619321f1c819099a193c402833b07c6187c31487ff05d6198c5c8867b0fde124c2548c93103d0f8e29a854707c618dc17581ad0356198c33286699aba07646be46658c9e0b5c40243e387c6198e35288268c9f193c1b6881e8c9f06b417281b116e21fbc274833f063e06ac327881903fe1ffc33181390cc9198e26481ad03620b1c74482f706b61fe4331882d16a216dc88a4665867e0b6426b4663835a06c474487f904aa3eac3fa466189920cfc0d681b109fe32343a781391bc60b1c88a82f70b6e3eaa327c4c909d206b40d881ab092a13fc646874f0272378c163868f07160bdc30f829d0ffd193612f87f48c0f132481d460596f642c47c5460389ca132c1b380e50e0e1c340448ddf0e0a06542ffc501016e10a407d45fd8bca09221b4c1ad035e0d742fe42e989c61a5a011c36905d20dcc01182f706d206c40d582e9053a06b42f7c66702c9169e2648d5a87d3139416243699d32008c1a986af10b61abc44586af118a1abc011835512661abc011834f11c605c401186af06a2229413483392226405a0f4c4431d41008e01182ff06e207a410dc673043507a601182ff06d502860d681ab03d20284600421b835a06ac733402380460da41f485ef035e06c418a81ab04362eca1f4c02306d20dc4357888a87c706b40d5847a86d30da474c40238bfe0dac19885ef06e61abc0d581ad02ca16dc29e8535002a008c2d383e307d2102c03c80b48bff3a640d681af036206ac2ff8b4d062917fe1b481ad035631f22fec0cb048d07960d681ab03c9088e0d681ab044507966b881e51aa917be2f781ad03b207b41768d0c8bdf06ac0d68e670a8634140868e98803b06bc0d8832f1f56007418a45db865e17247d545cd835e06ac05582248b83135420645af82723a122bbcd0b1a420a0c2bb45978dba378c87190de8b2b0b4c2c44593835a06c43c7458b85ae22b22c4cfef21b112f636e8de30979161e00081688b03378c36e832521c637c46ae457d867e0d044304577850a3faa2bac2d505b223422b9c4e9035a06c47478193204622b22b3c8610a0624ba2b1ccf903b234322b0c2d31ead018603080691d95156e12690ab0799135e5b1819283b7135c55f81db04b22c1229bc4350819135e26b83371522076c12f8b0489af076c582819d14a214dc571831905b23f3c3848de309ad14de29b8f3e8ab3126421584ac8aaf03346af455586ba032c0cb454d8b9e108a29bcdd50a6e02a44cb453783b62c141318a90852713bc14941db8a9a3a642aa8e9903b61ac458941db83b6294461f8b1109d614dc24a850e8a6f076c528874d1bbe1e8429b45558d522c5229bc53704c22a422a6cf7b132d135e1c581891621076e47181db0a9a2c4a0edc33109ae3c540ed8dd28aa31384287454d86620624588854d0a9f1254270874f0a1d15366f1833103122c441c58d6515c5076e0ed851b0ef515262718545898e150635f838a817f02fc2ea43c1863a0f040d2453b871e2c3229bcb7b1e8638a47c545338dba378c8208df70d1d14b61a0856488c7133c08d8462844317b42f4820e843f087c11083148a4b13cc72d452180ee01cc014451b810200fc00245199bca0bdc0c542ef8a6e0b7c13685390a5e0bba28bc64b180d14561028e0f05ee089a289c40b186633fa287c4c709fd142e3ca879d1bbe1b0c0ca8509a0821c5c5a244bb89d612ea283c6db0f2a12f2087c68306c2043a27ec393015e102225fc431095239fa25ecb4516ee02242db855889770d346ef87a116f61a5c05b85cf171912de0a3814d006109e627985e90849001600282788413001410444b5800a3f32023c005008d129e00290ce894b001483b446f800a3b4a233c0050c9d1186002904e889b00147dd4441800a4292213c0050bdd10560028ffe882300146fd4405800a1b221fdc00520b90f86002902e87b7001481b40db800a036a1ecc0051d150f360028fda875f00142a742f1800a0bc21d5c00520150e260028b58870300142b1437f800a30221bac0050b810bbe0028e48855700142ed42a5800a1932151c0051c550a660028fc4814700140514295800a359a10cc0051cf5083e0028548805300140144009801218aa016c4c909c600b201ec00502b200f41f041f388a6024e266873480ab024c02a41d59c12302a0e9c2d321ad0746800800080ab074402a802103a62d4c0f68b4a83a700840f781f917e507465eb8beb00aa0c1c17f836b097612d434181d303a23e4c35941d38ce22faa0e8c4bb17f617ec303841e821b156c086415ba2022972086c6010b99029626880e4814307c40ec8c18812b008418882ff044a100c20a405580aa2f5c049c1f100422ed202ac67317d50136086810f05ee374a024c33f063a132c63c817e808700141ab820504da37d46f9817905fa431c014906721e500c60028099014900ae00280a10129005e21c83f6800b0014226820f002d009616e8ef2802f0f3400b874d004a0014226802b0a1e00c440a84111212131c14a401780aa005c2558092802f015400b8005089a010c6ef8049068200ac2878195016e009414c82e503a61f5c7a1804c80ab00941e68910809b43a444f4049804a00ac1e6884e804b00ac02a8025088212da012c055002e001422680430092)) (q (ReplayFast.packedGroup 6 0x2843338f5503c6164c1a885350ac5078e0d681ab02ca196c0504015802a17dc108802283c312c40cd40a18bb606b40d580a103c607840f68d5683c706b40d58668814317dc2fe801504c223f43e780a106d2240442381e311a20d5c1f241e384460054168855f035a06ac2ee81b51aee355c15981e319e6055c64a45f78bee17f612f80148bef226c12980148bbb0bac45941eb9eaa07ac15045db8046084400a45d9866a1b322e6c0a909ba13d406685188b2b10d40549044888f1e846ef84eb0b2a064a1fec4f1088e0ff22e0cddf0f4243042cacf5b1815011661b804508f1163608280510d69162e028807d0d7103be077819a8b1312ac0b642758c8e09d4165458788aa38f201cc03921b915f633d800f0d01145e1c589c48a2b0d0427191028a1708a427ec6df0815120630f87952075119e35284a31fee0b9432585d70bba129c33d42b786320ada1d7c357075d0eae16f83aa889b2fc42ec41e989b207a210fc021043d043e27b810e8883137427e43b1865a0ec20a7c763029d0f7e16f83de848f0c0c12341db83b6280220ec6a70a2d0f8e2e18ea2856f0b4c15b43db864637c21d7d0ab08990eae1ab8440829f16340a7420988220822188c35b08cd0bc616f83aa852f0bac89041b183620f6a123c311075d091635282f0846709d430e41e5a1d21c1a0dcc2050e1503760ff8c3708d502ce24084fe804f02ac81640158a16005419781af0356089405981af03560cbc11280891f5616dc0dc85db104d005606e850b035e06ac00a8fab0452376419b802711360f8c0d58fd0804f009c119825d01560db40f281ab0fbe15f42c4423386da07940d58296802b037428582470b6e06bc0d58515083a09140f2836d046622840dc8089044a0ccc00a8026846706bc0d582450465145628a88a504ba1f9228ac1ab035e09142e681e50666009c2be8586852f228400ac57d002a2252119c33d03ca0c740b785b7035a06ac5bb805b0f2a1e7416886c3052e4104013827d05061bf411982351aae17dc6a9441d84b209943e043e384b61f3a123c5950a15037628583e30b1606b40d781ab0b2a14547d5822905ee0cdc0448247101a2d1436d85f101ba107420d8901185a211a2cac5c911f9162e00e850a87c70f8c285431586be0c522c4c0150f95161e1b68929002a238a2bec31d0b290f8e0d782650afa1f9405087eb063e0f8c71887b48afb06bc0d582450afa0c740f2457d835606bc12283690b0e1fbc42d80a106da15f44308fef10aa1e9438484e31ed608f41b3863910820b442c94587835606bc1228f6707c606ac2c3882d1f9e3fbc3844245866e09122c3c1ad03560b5c0f081ed05b2239c5f78bed1bea232a1f1c1ad03560f941f182f706ae0b4416b81e103da3eac0b288e30c02355a285c1ad004621cc28582590f7a222c4338369014220cc447831f07ca0f8c1ab82d710e10f8e1f18fce87cb06b40d78249048e173c1f24575983a2dea2b9c3551d01159e134911e844706b411181d983b207c46c445478c721582050c1ad035e028229ac5750b1622ca285c26504c221ca231c4951919009e01388b281430d7c2fe401d86a23d04703801d0ce6028211ec32b05ae0d9a00ac1ad03620054325835b05ca0b2200ac58903ca009c00a836d063a15f411e84a305ca068443084e10afa132c18e81ab0e0e1c243868ddf0dba378c3828567032a14146f88501027202dc08984290b0d08f601381e50b1215f487f84e1063a05bc0d681af036206ac1dc86970c72118c38387091bbe1b746f190e30a0a2d146f8860716ee0a0404486fd05ca085c16482cd0b26353417b8139044a08f42818a2088c70c740d0c2d906cd009e00a845d06da079445e8463004e1d343a78ddf0dba13843d681a10b1220f419f81950a06014409e8508804f118c22e8535004e187c28586068a6b044c28282e50b121b6c41e8ddf0f420cfc281857317b212141ad8c0b1195142e3d681a10f2a377c2c4883d067e13940ca850300a204f42854463915a0b5c19d84cb063a435c02d80e50e1a16dc0448705217a0e3c45b81df89322f62013cbd909323c8c45b40158a6a151c31b81e503be009c00a813708c622ec2e0883d0b1222b419d831d0c0a0d9c27086128c0b170441e85890b15170618e81ad03560cfc272861306ce0b440f081ed04be0b5c6aa8cd710da22b4232866088c7009c00a813708c516260d681b105ca2dc2231c46305b2162416c81ab03b233e22c4c1ad0356353466e8d7a88c74404265831d02de06ac16882e511b20cec86b826900b6039438386fd042e162443f41df8a6a151c31b8027002a04dc1b681e5035a06ac45e89170c52046c66d8cdf19d60b640ef8ce10ce633a214bc333052d0ed63ae84a907690a762298462853711242e04297836206ac14e829705350f8e3838ddf0f4218120f2c1e50c9e20141f18805035a06ac16b855f1af10f8e326881905d6196432f83e30ffd0796327880503ca193618f81ab03fe1ffc169836d103e0cec13282590f5e1fe41b487ef09ca050426b447b863e3b8434741e58a6a151c0f2863705d611ec33381ad0356059223dc64f100a079429a85470c6e0bac0d6906f1a95079640c81b1035607941f187ff05d619321f1c1ad035618a423d41e5903206b41f182eb0ce61ffc31481e503b207c46c343e387c6) (ReplayFast.packedGroup 6 0x3c5a063c189018e20a221bc6350ca1031e0c48093018e126440940c786ee10dc063846d07aa2efa063c43708da06241bb83d500f21ec469681890d4a1abc41780c7101d10de0c48093092a206c2d2843709260e3c1f6446d8312024c2498495103610561c7841488d30274057802281d31394264833f01d1062e35e87890c550626049818b03110bfe1bb837d0c520e2c737846c8313062417f84691baa097c448446983120bfc264849306fa0dec24a84e10932241c23487950e562f9c352891e88d30c7c2648377222a1a3c2db861f123e1a9422185a51a5a182433c83910bae083a17fc103082e12544914189987e062424c88eb084e23fa0c4c189062e04a4264849306fa0dec17f817109ca0cfc26d872b02721c1c662816685ff138409484c909260bfc1c783950932244c4268223121d0bfe1bb837d06f62efc23c872b0901062e0498499092a0bfc0c584690915062e24a849905fe17346ea818b09da1f74131888089db37541bb8bbf071e1f5413188788317031c3f387d50316109e221842685ff132427182e109320ddc17f810f109a02a461f838f0f6e21245df80c685c30df41bd81711e520b82245ce191db204a44784469813a02bc26e849306fe11a448381031dce0bb408f83e102d511a661f8189025223ac17b905f215d106e2228e5e85ff3ab408742f3873e028a170c34d0b25062e24a87dc821f12544284103892a23c2063c31f0682138c264837d0a46147c293837b0e561c9c3ca87a504ba1a4434b82630baa1dd4758400581a60012049c3790126040c407810f0fe2031c41787690eba04e40c586a918aa106c73040c78126043c3f880c720d2201a087c093021e0db441084e102e20b8441785dd17c50b860498103101e0d540b8810f06da2084270818b0272050440382e10a6a18e416582f90d523c4a0c5c093021e0db441084e10a2d040e049836d10421384081810f0c09040e087836d012620843f88103105e062c386870517f9040e049836109da024c087836d020620820c5c0930fe2043c1b68821105e0d0417980c70c72201c0a582e506b23bf440083190341050e36c878d0c85043e049836d09922082081c4e10016001c1be851f0a4e0de418f860504c60214300874d0e9e1ce46f19145091a1a441568143207e1b5a063c4e706fa0de424540c18956040a015c147029a00aa049c36d09ba14f45f080a91bda0fcc88c811f0182024c42b810f123222fc0b884688127044c32f80928183062c17b80c1032e052417f837e8183031c060802281270df44288093107d14f62fb84e10a7a05c432d453d8a7a38bc61f861d0ad2212413188348ad304a42b4461d82521edc2b4c1892232196229ec53d0fba359430e87c48a7b198429e88511baa446444082630cc623c229ec5f70cc213846ea8d65223214f41bb83790cca11a43148bbf179e2f145ef85691e19199645a8663107d14f6264853d04c621ba331c353053519862fb865f82e2138432dc37b06fa13243b245f786da1f84087865b10ae05c42fb891908d2359445f45f786da30fc71785f711ed196e1b68d65223222fc30e89190252062432ccead05f20274667837f00460bdc251864fa04e065a326c35d048a065a30ec4cd0a79043e26e836d09ce13a449888570eba4464087829888d30ddc1be837b099a18a4234460586fa0dec0b8876485e713841be8379228a14d436082f31f2d180618f86008bfb17f471e460186fa0dec05982f30ec917f622b82988bf71acc79745f784c6221a2f9c05f22e639aa1d8c6af0761122e1a3864109161b047cb45dd86fa0dec273872a8a6b0df41bc85348bb741042688cec8a2f0df41bc85168a0f06ac011839708e9007688c801c897712ec28345938686136a2b1c3610535150e38781a48a7b0ddc1be838b0c5239c229ac4611e0d148608f83808a370df41bd84e71e52300a0e4cf170b6e072472f451788c21cec24644ed97761ec2253c4a70d21136e0b8837d06f612bc3768192896f43040c9833f1205129e2db8f16894b01e407c446988d21cb2113c26d05be422c0d68efc8083081417c8273044e3804020802288df145c4de44679bbe1e842ba446186f60df43934427871e128426c84db03d2102422b8455014602741f0859b07ed10562d2844307ed0c1e032874885ff00ac7328086809b138c2728a66800b13d426e8299009a0c1c17f819b000a374a026c173009a130a208c08709691016065824a87f713b4218841e802b005423343e5802a146a1f0c0150a410f6600a84b68443005411042ef802a0bba01ec0150079010e00a8042805700540154031802a00c2002c0150009082600a8208808f005402343cd802a129a1d5c01519510e0600a84a486ff00542374311802a0c421bac01508c10da600a83aa85e3005421342b3802a1052155c01508210a9600a8404854700541fd429b802a0f8206dc01501b50a6600a83d8848b00541e64223802a091210dc01505e1083e00a838083db00541bf41e3802a0dd20d7c015055506b600a82a48357005415140a3802a0a62050c015014500a600a820e80470054014401d89aa2f840548f5f05350056050821b014206b40d58165002a17ec00e85fd11f9007605081ad0356059400a85fb0a8614f401186a9003a17ca00ac1ad035e078c124801483c700540d681ab02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x430409c82cd03963c6c139846886ef382c3a742db84da186a08ec2db023907862e48e5c80cf3e3c0e780671dc907360da82d51ab901061ae814b05ca09d40e682cb03c60102098c1311bda3cfc09384b301360dfc0f0830102220e02183c4f30d3e191415242e185d63fe2158c09d06fd08f61838608837715fc2f186450d36078c104859f0c11062e36e800306561344820817f020a00bc77d4143869a05c46ef87a105621bf208ec32d04da186c00341038c3e19f2022c1bb1e160112063c20506ae37d46ee8f650a1a07340f1409389a21b6c3ca800b8a222dda004c2f71e35001e37387a51816430431c8139037d000e00182e10012240c003819d04b222a2004c00b08c2002406384e101260cac00180c7099605bc1be837b0eca1cac08186db0e9a1e546f5874711b6043e19d823c80173f8400340098e0e024c06384cb02de0df41bd84e10e55001e04980c7099605bc1be837b09c23e6c00480930006212418e8007077e210a003c009018e001c08782e110c6005442e400781260024001884905c2031c2658529000e0df4291837909c22f64300874d0e9e1ce436e848d228a1414156814319f9000e063809309960df41bd816f09b6124c049846d018e132c0b785290016000c1be851f06f6138424a83770e521e746f5861f05da1aa4340867b0abe0a1c0c5811c88db0b84276809308da031a230c0930656031c265816f06fa0dec27684af0e521184371879d0e9e2d143488501011216dc28d4517885e072226dc4e10ec9002628b80c709ca024c265816f06fa0dec292832b095e1ca423086e30f3a1d3c6f586910e8e002426d88f08a4b024c195809302de0dec1be80c709961394394879d1e8e024c06384cb09ca0dec1be816f095e1b8c0bf808908c21d3c280851b88523912004c09302de0dec1be80c709961394394879d1bd611843a784af0dc605fc0be870f0dda14ac29480030a46147c293833f01d200241b34517818e1394170809308db132c0b7837d06f60cac257872908c21b8c3ce874f02fe37ac348850101121d1c2db84291c8a248a170c0c709c6024c265837d06f605bc394879d1eda145c17082ed0126031c265837d06f605bc271876509261ca43ce846d0dc63ef43a785250d5e3ea42be851b120d1496049816f06f60df406384cb09c61ca43ce846d0dc63ef43a7891f0a370cac1ee4517818e138c04984cb06fa0dec7de874f0a0210a40b787290f3a11b4371851b02fe022428b451b8656024a28bc6910b6e3912004c2870a220022170c5170a36031c271809309960df41bd816f0eca0b84424451b818e138c04984cb06fa0dec7de816f0eca1ca43ce87090dce1e9418e834107720d9c31c82d10a3604e4281885d093221346f5861f1fa9146e1be837b018e024c7de84e3068211b4371850502261c2418e836705a2132c0b787650926059a28bc517226e145c1ac814b018e138c04984cb06fa0dec7de874f0a0205bc3b2846d0dc6146c3e8842b1f6a23fc47588750b9207a4081451b818e138c04984cb06fa0dec7de874f0a0205bc394879d08da1b8c38487a5063a0d041dc83670a0a36ec31c82d101da3bf43e282870c0d145e28b80c709c6024c265837d06f63ef43a7850108da1b8c384851b063a0d041b38dbb01da0b5c3e6451b818e024c265816f0a36234a28bc0c709c6024c265837d06f63ef43a7850108521e9427a80cd17760ce4804869689db138406344db8d56247a245c5a10c2111b604980c7099605bc1be837b09c612ba01cc4f30a4a0a9401c869e87a7128c175846b03fe18d42b6867b041e175c1f18c3685ff13d4066819f886a1092063c09309a20db417f8093033e23dc0638931068205bc1be837b0e521ea434b85cf07a6215c24588a3125613d47d380cd08d9122e1b683d310ae0bfc1bd837d018e24c4049816f0e561c1c36d819f11ee0c741a0817f06ce022424588bf00da1f8449580cb096f112c07e448b86da067c16c88f687a70db40cf88f705fe031c498809302de0dec1be87290f523dac31c84af0dda1cac38381a507a612dc16888a302720ab446f8ef305b222fa159c2ab05650f4e049836d033e23dc0638931068205bc1be837b0e5212bc3d486ed1841067e1b6819e86ef024c0b7837d06f6176a17fc36d018e139c498419f9e7624aa0c1c31d028213a426b40c786da060c3f080c7033e228c240825d11ed060e89a80c786da215c274809306da120447b84d106f60df40b7872b0db6410419f84db02721e54383832b20763f3c14388bf07be0b5c46f409386da031c410809309260df41bd848b1232060c42b8171099a125c274890b0e561e5417f89310a360e2c46f88bf05ca09b419a81271e7e059c0b68f0f028e026c1f042ff85fe0db4063882109162464049841711ee060c42b817106f60df426684e90e561e5424b890b09260ddc1bc838b207622fc30f8465024e0bac3408ce507a6339a17fc36d018e1a94495418386da031c41081831db20db40638821091624640898517024e22fa0c1c36d018e122c48c882109da044c0c184cd1bda0bfc45f4517899a0bfa276c36d018e2084049849309ba02bc04e8dd305f20bdc1bf906122320274234837f0c9d122e1b680c7104230fc47b8e2f110e122c13187e089170db40638be1104112063548e9888db09743f04189885e) (q (ReplayFast.packedGroup 6 0x77c55c467998060de43d246538ca61ae44be465384ca3da44b082eb12fe194c1dc8c030c7211cc4ba46538f42024c6b2893a8b8b0bac2518635052e3ae4340867b04e243522b1c429039226aa104c36104120c1a1d1c2eb094618d414b8eb90cf61a0413885990ca5088e111820985c204ac2b14021886613d41758175025e07fc80e84a30c6a136409a84770b0e3fe4010809f0bfa1e441d18208893f26c4601899287db169424f863509b20e3c78b867907da16fc2e283aa8d47192c351478184aa25923bec25d131513f622580ab0b9213f4013477b9fda3c6a3bcc6a50bca183a3bbc44f21651dd6268809300b643e40724773889e4542283c4d90a0d1dc61ec8273006114ae225910a82bb01d40ae852a8edf3a44207451399fe3e1c2894769a272161c2ce4767828e43f23b1c269038e3a3c0a090a881f310d47b1873b01f11d8625182e502d11d7e1ab8f1a82230be408842798d4a09e4107857e8ea71d4c67f475b964a096456d42f1819e0bc4125474980f22e52001c0031df1018621f80608e8f23d40b145758f4a1b9c2ba40358bce00d23a2c2e520a909ce13981231e9d1d0e84881a48e830df43d2421384261bf239fc3970811103e6198f87081d1cd608281190a4d067e27980cf0be2067a050c0a100ea1cd20f2c1e506cd1136102844c8ddb0814376473b8192008a39bc07102d502865dd8557060605140a4837f01423d8a39ac557019a05140a480a101ed1cc62518ead025200ac0b346ed803e1bb2396c4a307911ca61ad910c8e3b01c401146a386b6390477e8fdf0d45162603c8588894b04840958022887310e425243c782724162103c2071ec506a60d381a90df909ae19583c6836f06dc011400d84d60032030c557019a018488387991d951c6e8848fd88d331a6474740c78666031a299c32b0a651c6623386da8a9b2d7c2a5c0b70a99146e2a5851a8e2f0b4c0c14509820a142218ac173066e0c52200c34121fe3e2c2fb86e708011c5616c8fd88e27132488a471197fa00b43a786dd0a211c0e1a58e3f0e0618ec31f850c8dab082c01143c38daa0f0c7ef83de8d331bac3d486988e1b097c51645f38be63aba238c6a508e11c2e19c90348e030cbc79945e184161782376c35d0dd91436135850c8def096451d46f18c3e181a16dc2df05b51bbe32085648ddb032c85085548cff19fc16582c90b323f72372c2df201d1b8e21f907c842b024c18f9007028608545bb43138436010e18980428dc30c6c18c89628bc30d5c73a459b8bc2166a021c2df00851b6617b8e0a8da3033c2f38f8c8d8f04e475e46bd82de1b847d24237847608da344c32b0d1108de05b82370da1166e2cd860e83070d140c14521824a14822f9c6c701c21af20f0c6af03c1154624a855087a71a941e945878d0a161a1fec4d507f90f561ea85f285df0d5c17745978656165a26bc33f09ad184e195861280870ccc02146d7867a0d0419f8a3c8da7132c18e80b28da303fc69d8d031a211b2e16883788d93277c05689dc8d8f2b2412b8a9a8d8b45bc56546bf9bca0c0c04346bd98b21ae61318a788d6f0c9474a41ef83fa07bc6b9447589b20e5423a46b5a1e208aa34fc42f0b3a3c5a349cb770d221a2619289f68d0f10a43284617840a41cc03d803b20a10f763738ddf0dba378c3a683dc8753185c1d4467795920fa452c43e786561e941f387a88ceb0ccc6fc45258a4a1b1a339c4cb098e281a058c3970162102a338cb2315da436c506466da1c61d3a334cb17140a436c57243ad875a36aa332c433083d19863a787570e1e17da32fd10115c9074e0e989b08a1702c4285465b9bbe1e848148b7a8cb306ac23b41d3929644044c6409f8532074c04f8022862b1a0c10283148ca313948a9464f84ba28ea321c3410e9a40143ab45cb8cf63f5435945a3933a0e2c4c1459d8b96170c01441d383a6008a2b6cf490ad90a461a0834b052108662ce85a30051074e10c808681d31e543ce8ddf0e0a03a2056c31903a5026e04d80ac8c572ce424d8b328c3b071c866460589ca1b141f44601835e1832056c0ad004517de18f90e31f9d012626880488bbb154c2c545438e9e1d5c871854281df051408f80ee8bb70d4c2ebc6af1ef9072e1ab82e5088e09d40e58de920210aee15d87a68bab0c8c0bf42a58c620a94230c22108c1160e33d85830d0117362db901e8b8f04b40b345a18c9a12e408f8eda8b271a94843458d866e449a2c5c5291d610e4e14d842f072601dc1fb4381813612cc1c0837f0221147e197851985da39e2158c6f10a3d001627a911909ba00146af82b10a31089e199817504da052c1ac8fb7201a011c113456d8dbe103a2b4cea51f69156e09280ad0d1114f62ea87790a4514d631587870a1914ae08880228a531dbc291400380061632293c0030b1514260018508801b000c006452580061ad2291c0030e81147e00187448a37000c5cb450d80061d0a276c32f1f05136e3178633055512be1ae81750b920ccc10285c71de23d9428680b1035e37cc2ad446d87d6115c06d4245848a42da230c6551e3d0efe1348f3c86fb0d2c898437b8e9e0de636e8de30c362d147fd8b768377000c194834d09921404729874d0e9e1e846f18c0b1ab61a4430a85790aa616e43ad40e388521a940dd40498092038c076915483971e8460586391bbe) (ReplayFast.packedGroup 6 0x28e40978635052e0b8475c830904e228cc8a78cd108f60c3481285b70b56154c38385cf0b6a1e8401483b90ae218f429a418b89c60bac8ad8bf11376125413740e3866628d40718ac50c6a3ae41fa40e3866615441fa874f05b6400c4f04057804202fc26482eb00ae083419f80e317e206c41e982df03162aec4f282d70305062e0c589df044f12540b1418b867e13240c541b1804202fc02b820d01c62fc419981b1157e008402b8227041906c61ef81390a0606c4373418b892a324a071c33f09920bac0c583d305be0d6c55d814101c60b021adc33f099212546468141055309944ba418b8992062c24a8ad7169201cc55f8227863e1394173418b867e323409c814107be2afa09fc34509ca132427f8c8d18361d3c09f86dd031601f45a2420d80ae089c56483d30d4a08345624057946a0c7c02b83d30d4a28e42a887570e1e0f0c519914f21ad09be199837b0109083651a870b092a0832113c13902820f7c55b40bf81ba09bc0108227055213941759141017e29d456c8cf7157609b41ad89e50126377c3d08f1b0a06302c17b848505b61d3c042435b84da0cd40938f3f005700ac3a340bf81c20cfc18f84e502e2132412f8a7b092a114c7d68c8d005a14b463f876500a216ac31f807f017d0ace4f180790b4a1dcc7118d1285532b2c154834d228629c444c84e502e2132424a855108a600b42b28c1b0e9a1cac2dd85b90c7618fc03f82b085231324272834d02e21254229802d0aca306c3b285bb0b7218ec31f80b9056109be01091491469089e06e826f05220cfc18f84e509920bac11382df05662aec173c14105ae135a16fc6a504da0f7c325835b027219fc2498c8c85670cfc26484950aa232343a781410dba378c53787130a220abe6b289de844f0a4419f84c915ae089c24a8c8307bd0a4614882a981ba2b12148cac90d4a15443a68ddf1d1e0f0c55b426f946a09bc51c83d3147509be51084c90aa21d3c36e8de30e26359428889ba847b132c19f84e50e9a1d3c6ef86dd047906f629281bc847b140c0ca85050e6a36ea116c9eb19ee277a113c495191a050455f416386660cfc27284c909fe1b4c365874e82770144284817c82630b9c1968193032a04e405b81630e8e01c403a8309082103962728ddf17fe140c0ca80e5078204ec098420da056123a0d8c2db13d104c6017852680af1bdc51a4021819a00840988057026b2ac479d8ab480af40c46b2897713c2132c02b8acb09c60cac09a8a71044e2adc148864118062e8c3d283e7085210ac6f18ac5094e2b0a09acfb3026a1254562413582ea393c7d88fb31592187c214849309ea04d202bcf6915910086066802100ae262c010820d00af06c40108131045a08f4575832f0d52015a11ecf69045b06c40988021045a0e34575422d836200840988f3b15da37544f78787092a1e14573420d8262260c1a986af05da41b417c90551302019c15e42098e9e002e36e8de3001507ae6ad8deb139905960b28e971a2506c601081b0829f13d45af814f0cc906c6129825b12c500860108361177606c410480208363008410685f31ed200820cccb4516ee02242e640778886122a039c2df0d45008606690310262008459485f3044e136c2658b050c8238fc023c49509322c8421b8b1a804304c426d804700e60ccc175802116460a243a786dd0c362d14184827104de022421985c9045a19d415940738d8a268a023c13109b613d417581eb0666089c0108073133a263c3208c030f4a1e9c6f186c11bd62e7430f81391fd206640d88047053d01ce010822706660bac11e80830f0e125424c833316022c5c601807300ee1e9404f826f0c3508f61d182eb0f0e125424c8b1707da421a0f5c34b05d605bc098847312ce0c9c101823d010613d43ac898f18061e946f186bb0b4e099c30f81eb00760a6c17b829f0242054c1ba423d92ce08f424a8499133a10dc4cd423d84060c9c27a834b05d605bc3ac898f0c82300c3d287a71bc61aec3608b770b6e08f44ce8453173a451409c82a9055e0e6c0cc8d7d1a121992239c4f506960bac0ba825708e62a5c21984a30c6a04d62ef8135084911ce27184cb092a0f9c2b28c030c7211cc54544dba0623594506894122be282c11389fb18061e9c360864109ea00845038453092a2e748a281390736066c33284db05d60c0417b8297140e2e7409c90c5053e04841ba478f940a129c503478d892a1e2624c8b168bfb17f483d43ed8b4a10cc31784db1d8e0bcc304423d886613d40ba85df07da41ec11e8ec68f0f0d2c2658c7f1c7e17442e9863b09c63ecc2eec4e3099613fc3a78de318fe05bc195802d0d1e0f5c2ee47858b9210cc27a81750e07177c05887851f4d041e1a58203064e132c0b78bd918fe38fc016874d0e9e1d5c2e886410b761bf436e83d70e06041c0be413589ea05d409a878580aa17f23aec42b1f610bfe2e782fe8e7b02ac2e49167004d1ae6807874e82630334098467986661712329c5b70059177e2ef85870556028c1ca90808aaf11140e4443988964252066c0cd09ea155c0a28149086a1084018842508721e62230c25513b1088e3208c030e7a2e72104c75d06c20bac104829b008e3fa4170862f08c104c612c813104ca25ca098c653044e0bac098833304ca25f449d8975044619e44bf468186660de43d2874f1806))) (q (q (ReplayFast.packedGroup 6 0x125454b413f865613940058007099213fc3a786dd1bc605f434781130c3e067c3dd8967027e0ef44b2400b833a079c005861904be2702005c1e703de132400582090542085404242a185d60c9c0ce874f0dba378c621917109b61a4404481130c3e16dc150421589be3dc2104c00b064e079c0f7800709920674782871112bd002e0f381ef09920674104800b0e9e2ff45354209833a079c003819f12b9079e0f784c909ca13fc3a78de3042a08241948d5b0d22154c0f3861904be16dc272844b07960fe450643cb8bca1a9430641e7800e085410481e70a190a8621c82a0801b139427f874f0e9a05c46468c1b07ae1bf4028800c841313240f7820885131444348421583de1324104861904be282a104c4e5041213fa0f7c19d03de0854123c4951389085610a81ef0926001c0ce84f9092a256430c8a5505120134533834101261e8434a824709322972123c63905d6299c30c85cb048e1904527428988960d7c2f286a5082108562cd81ef842a12540f78499141d07be1e58007042a12544a281e70512124c03c85a5089e0fdc61b808303dd0f2e10a85b485130a2410ac0070796117c0f382eb0992125410a825f03ce09ec175832709ca124c27c8b2311de0d341ee86390f12149603c85cb026a3db21eece9f18960f746054215933a26c404982150ae2264a22fcf050797001c30c83cb05d612545908b39012608542b88b108797067c24a89ae800f132429280070b9a0f2c0f3845f04ca274222fc4e509fe1d3c6f186dd0e9a05c4024832b0d3a2a5c0be868f0d22022c312845f0b5b1cac2d685bd0dfe1daa1e5c5cd0a4a1394264800709fe1d346ef83cb0c02276c1a68565218218e409c80250282273a300c4e509fe1d346ef8e8f1dda076a1e5c5cd0a4a1394264800709fe1d3c3a682eb00921804309826d07960d5c78d8a9c8c27139427f874d1bbe3a3c54846018a4a01242e684e50992001c27f874d1bbe3a3c7c08eed1515173629284e5000e3ecc13185cd0c02079c5068a071016183e19482908c03173429284e50992001c27f82631f661d346ef82eb14163a3c1a881db04da3c6c50f45cd8a4a1394264800709fe098c7d9874d1bbe17340f38f731d1e27ea2e6c35f0a4a139400382631f663e4450540078a4a001c2e685e1892a27522e6c0490b9a12547c08a968b9b012424a8a97155633dc08e8a8c85133c142da4007800e0a240f385b5892a2862144c49504c6281a003c5250b6a3e0429285b503ce13247d286dd0e9e1b6c6ef8e8f05122ce40038b108b6b13247d286db0dba01242da835f206a16e624a8b208b6b1d3c02482eb1bbe3a3c1448b01164615c6136875e8a4b038429281e70ae2166e0ce8595892a2992292c0e10a4915c60ce85711372271c0f38263138115c60ce852503ce15c47d984e31f0229aa2b8c1e70a6b0674516452d85623ef2292c19d07a1148e860852716f5143612f89408a132f642a889d489b737ac6ad89b8894b050426b448f8c3e3f92245c26d1ede129423dc1790bc10fd62aa8149028a007c065835d00ea0fd2041c4f901061aca239c5a5088619f40f68ed0888f154c1fcc17109fe1d346ef874f069a31fc2b28b7b21820f5c2d585790c76121c291876500fe0fe2208ce5506f10da62bc8de31bd618546f1832b16ee37ac1eb86fd0aa616ac28642c1828210ac16042ef9bbe024a105ccf71651030e50d8cf713fd021e10580c30132021a123c2ef0c6618bc1b48247014606bc2da43ff9d6a1d3a0f7c1ef197901de221859b014601dc30043f58daa41c21f8c327099605f21f6c0ff07fe03da062c4d901920314018873f00450f767f3813a879303fc07e807100610e8e21a83a281c71d3c36e874d1bbe0c9c621817d0112038a1d1c0ab0202081c1bdc0750e390de6306860f0b32028a1bac4e509fe1d3423383f086b70cac2728c1b191a13fc70d813a84df1b4c168826e845b1a9422590850bc613cc2bf869b0192107c3228c9704590b7e36e8de3168a423c5bb42af86560f72116c0a30c11089e26e859501523d7a106c44b01561d2439e41b18996131c4e241358f2a1e746ef86c303260f1c82040bf80ae02fc09a418b81561d2205fc0570362062c05f41b18042015c51880bf12e601244ee915d1569062e27e8ab4817f015c09a805704be29b202bc02100ae02fc79d8a3b15be1324196818b03620b6c00341b199ee2afa0c5ccf7065a062c0d8822d13ca09b414b41b1987e017455d418b99ee0d3424a8c8d0aca04e431c81bf055d04c621581c915a1043e1e4807902261b1c0b540e3822604c205fc6cf00af0bac01080bf0666015c07186d7031606c41068bf1021e089c136829715b227940b183790f4a1b9c159cc0b05531214281422786660bac27c8ac113be2aec1bc84a30c6a1a043d290390b95043e01080bf00ae038c36b818b041a2fc417582a7045a0ccc1bc8709021d08360d8833320060834154826d052e27940248978841b33dc132897e836313240d88bf1041a0acc11382eb13d6277c24a85511f5a31fc3a680b70b9e1b8c22342b383622fc411389e8841b06c45f8831f09920bac153820d13d627a432182b309362ff2106c4e50c26043a0d8c2eb06b612542a8826d02c61d3c6f186070c3e305c132893a8317015c01080bf01c61b5c18f8333099220e451e84e30316) (ReplayFast.packedGroup 6 0x13a083c4a300f21052079c2d30ee9012e26c855507ea021c0798149028a0dfc0aa8031072e103c02540f381e6155404384b90292051428340b58eb2052c17280b50962049484e818681df44640778145048a0dfa077c35d0c9a066c08f80ef09720442040c005010102d63ac814b0b410206270810703e606740e38081152e29d47f086a903ae0af45464081819a041c0f981c703ee0d8427b8209011e3ecc249821905da1aa40cd8de51992020405a83e5006e05b210ccf691641082608381f3033a071c50389e51fc21aa40eb82bd13fd07de240899c838f06740f98107038e3da455441c784aa3da456b4107838e07cc0fb819d0042041c104835304320d4c27a819b027241a41118a8d04d2300c74290e30f49088e2718fb51f623ecc36d842b09261e846018b09021e2c4210ccaab09c23ec47d9842b09262ce40878b2c8413008419184cb16462b1454b84e10696080c7da86bd0db6099c13487a116021a540a5835905ca3c62083c19d0042071c0b781f3019a25e4083896a83ef07cc0fb820904c6097453a420983ee07cc066897904aa25aa0fbc1f3000e07dc1048263150605dc3d18a8c8413098c55541f783e6033400389b1130e05dc3d18992838f07cc50d84e3000e27cc0fb8a0706a606744f284f520d2066c4ff813904d219040e382be83ef07cc066894504c627520f9c19d0042079e1e28550837f283460189fa82ef300c6eb80ac821f16941c94107a0d226c44c98741093d038e24a81f281bb11844f440918576300a041c17708ae0b0a004c1410445001e06e80e3012209ec0038057010600240108255045a296206ec0910106002413d80070042015c08380dd092a095452a410784f6095452d81071aca2702071c091001209ec003802118e90246041800904f6001c01080571e761b3c06e85951aca271c0838a6a8107002413d800700423274004827b000e008479d8a2c80133594264827b000e015c00480830122038c24a81bf04f6001c24a849900ae0bac270832b01ba0d2421c8deb0c3e095458b85931641038e0488083001209ec00380570692138464684ff02720f7c0fb8255045a1042061c9a51f5226ba048c6cf0107002413d800700ae030c07182a7021e024424a8083037f095406e8a06810709ec00384950932015c1a484e1065610e46f5861f04aa03741758b21162e421c03c80828123138412a8091141a0ca409ec02d0b760fe2048c4e109fe1d3c6f186dd0e9a0d24646813d183602f4101832b0d3a136c0488deb0c4200320d3c349191a04f460d80bd08c638fa087c0c3001209ec0038057021e037424a825704aa2672087cb8b06e9038e13d800700ae002406180e3092a037412a83bc81c70d24646814104aa2c1c08389fa8187002400380c301c6124c24c84951e760cb413d826d052e001c02b81a7143209ec196826d052e001c02b834905d6138408e810f1659069e4d7845f1431038e1a7826d065a09ec02b834905d613845c58c8d09fe04e43a6874f037e0edc78d80e305b6252a071cf130cba1cdc2d940c39e7609ec00380e3092a1264249800905d6015c06e834909c2030c22f8b2b021e26ba071cf3b04f6001c27084ff0e9e015c1a48c8d028200241fb80e303b5002613d800700ae0d24104800907be04e464681a704b2079a0d3c6a907850026104827b000e015c1a482eb09c208640048499092a0f4c18f80dd092613e40d38a9f09be275443e823d07b90f4e00482090432079e06e81e68013082410c827b000e015c17584e109fe09643a7874d04da274454e800905b5086613682eb065a0a5c10c85090aa2069c08e89d484330d3c196826d0e9a1d3c78d82db13b5082613d800700ae0d2417584e1041208641e986a50d56149424c849503ce2a7c4ea831f210e10e437845258692306c0fb80b709e610fc84d421984f6001c02b821901ba12545544219869232340a08a90841309ec00380570a4a04fc06e8349041208641c18a928a4b3cec13d800700ae03741a4821915210ef61de8b00841308240d344df83ce25ac02489d489b70cac09d41f7869213845c58c8d02821e040fb44638c76003222fc5691d55113e16f874e88731e543ce8ddf0d86064c09dcddf02e206540d4813a88231d346ef8e8f1609001e06e800687ef1b740ed8fb5132d0f2e1de8b01119e263c3078b06877b0d1467b814108c62c8a10cccf70282069c64640079aca001a104c49519ee2a320d3c495155504fe6428a9c81cb132c024833f01ca069c0a1400b843219f2003c19d0992002c0038a291372186451285351e0a28bc271834107ce1a5c7b58579092a138c4dc83e70d2e0cac27f802d0e9e16ac6f184db0c421772003c00b027e001c4ea89db0c32274418f82eb0aa21d3432190e9139d001e09f84e50016001c264823104f613e419583bd06ca0cfc0f7849304120f2c43e8aab07ba18e4175852509322a7a1e5c27b04621324003800b027e0ef424a81ee841309ec11884c9000e002c09f83bd041207ba1dec4e50c322a7454b83e7055e302c860863902720bac7798e8f15150a86605823d8c72149209fc00b000e04fc0cf8938827f002c00384c9046209ec09f81ef033e082210ac32b0dba378c825817c841312544b541ef867e0cac272817109fe3eb4646874f0dba0f5c11e813a827f002c09f861903cf)) (q (ReplayFast.packedGroup 6 0x30cc5af81dd04720b9435283bc8103021c2258499162e16943bc80790eee3efc1de839101020b94323863708e5069e24a814381ca06f42728673000e13fc3a786dd1bc6050c5738a07152e0c8c144414381ca0a840de84e50ce613fc3a786dd0e9a1e840b880070546436c53f83f1064e045c0d380bf04060d2484286711f1638fc0a18368834f001c07281bd09ca19cc27f874f0dba1d3402a81a7033e2bb2151c00713de42141518a0c837b015400381bc8543039402a8b21092a19cc00381bd1642139427f874f0dba001c50590db15d507966ef87a103630d0c860415593a239a44f740e580a2055419f81b1054a132c18e825f05420aa415e80e514ea0e0c16c830d05661c1a072c2bd063a08c40728a8d067e0b9416c81e4857b436c36e854e8553440455586a51f4215fc2a38a8c8543132c19f80071506421454482a1017e12541c142a1800e2a0c8428a89063a0cfc154849b150201e430182d1000e2a2427284f907ce0a82154c31d09960cfc27280070da613fc168874d0c8643a453e427d89ca43fc04986951bbe0aa2072c31d015a039438340f3863a03ca109c31d09960cfc27281710da613fc3a6874f0dba05f40bf827d04250aee16984a4856f095405f42a584be27542638007139a125412241b182aa01440d882a504be440455442b39bbe1e8415940f384d203ca152c00715ea12541524223800e088a152c31d09960cfc27286d3191a13fc16881390e9e1b74767817c8447097c54341b182aa06c412f85e0838f0d7c72682510c72071415b41b18362071a0aac055000e01f40aa82470446440451482a504aa28e2152c44b006a08662f384230e96169403c87770c16100c07d415580aa42140aa821884471254522407d80aa08f403e8209a20229920c3c259017d01460c3908500a219cc2498055000e06f427284ff0e9e1b74104822321b62c82111c00715d508260288a0a837b2704082ca4122022952028c187092601440d8810482bf132c369866d09fd04160c38051210a0154249807d17b21d3c36e90db04be28a203ec055138d0146249820909ca0144225815f000e097c4e64051867e139400381c709963eb427f8c8d0e9e014436e85051b760414017807d044621ac0de422389ca132c27f874f1bc61b7428886928413015400390851491061e2498055000e061c21482230ce63e8c27f874d0e9e1e8436e8671034e08247c585cf05460c8c2ea8089220e194c20642a38a92281a0d3cddf0ce603840038a4115ce27bc53f88b116f643041f88c43064e041408c85270406050c0d342238926061c214822302aa06c6264824482ab01540d8815505462ff433683ba85474404533415580aa0552111c49300aa0864272822302bf132c0af4223867e139400389f3139a27e4263850f0636190c1c180b304461d32122c33f09ca0c6416c80b282bf13fc3a786dd02bd08f60038a48838f001c4fb41878926001c0e3844b095a1d3c36e823d030e19cc12290db0baa022454b81b50a25091600389d1089614ac72841878632124c25687570e1e061c16c8fce830f124c25687570e1e1d3c02a81b1030e055211ec493000e071c256874f0dba112c11e867313de29fc6218089096d08f624984ad0e9e1b7402a8219047a132c0afc15f1b7508f619f84e5095a1d3400389f3139a27e4263831b04aa02cc3218223817e0b4487489ec8433001c12f8a228413270486d8a54838f10d427c86b31a79061e36e816f21b617547238a29030e299a0aac25f13710206172912f06ae1d9c0114055810201540a4c17509ee161c1b082a506c2044414d410f84d20b4c2d74055800a0524040800702aa01540878209085210ac0e3822305da1abc10c422383922a5480d825d14e508260a48f3b021e132c27081550a021d3c6f186dd0e9a05bc02a808109b2001c25186b70d3a022c5bb868f0a66154c22885ac821f01540aa8149010205d40878429085608244e9410f800e2734040826513a20c9425182ed0d5e043c0b289d28433442c2bb405580aa3cec0a4410f89460d4c08741658992138424c857d091e13ea02ac1550292059410c8429010205d402a8e4e843310ac214808104c605d4502820989ea161c2ef841f05e607a20e3d01b00410596040815509c23ec426482630a021d343a787a11bc606fc6ad814b06b2187c1398111054505560a480cd0992059449c8971038e3cec21480cd12e2001c4b18149010205540a5835909460b94139812d0545071e06681c71e76259a0e3c00712c60c8c27085010e9e1d5c38790e3061904b6096839721ee3b5a0aac429039205540f9899082ab05dc0aa81df1335061e19083410f160c320b2c1491e760592033c0670c3905960a480cd0102001c0b286b7030e10a40e3894103ef07244cd81f3889e077a0e3c007010203340a4816509ea406c3ac802102ee09544ba418789c21324280874f1bc61b743a687a10512061a02ac61f00aa044427a85df0bf9061e6018e8282cb132426c84e1129626340b281678a02077c2b1416589461d3c0aa8533133212e43ac4149829203340b2816720d2198c4cb80810222187c7278a9082cf03340ce85f282cb052483481da82ab1d343ab87a10e1e300c05689a282930a9c04080cd000e06742f982ed0cc604441b980670cce05920a2c64d0246059a088c12d072e) (ReplayFast.packedGroup 6 0x25544d184c9021a1e543ce8ddf0f421c14073410d8992260c19085a3084e028c4cd40eb821a037c02a80e51f46001c0bc8aeb16520c84264850109fe10a4215849316360394264806b000201542a88cf716422c1409484a7215e397c79181890f2a12e43188e1301d617e20bcc10d01be01540728fa3000e1d343a78ddf1bc60b145948aeb11f606ec19084c9071610a42158b21094e2c6a086c05514b20396132810d00d6097c02a80e512990436035825f00aa253419f800712c61b843ab870f0341039627280e5000202144b78427093225a207cc007150d0396132825f00d625ac2a88007078a258a06fc06b0cad03761d0841e81ab0b0c78290850d4a449422d857e817b0d0405940a985aa0a32011d1191db2035408f802280d70004032c6cd05f60fcc08f911901522f8421a8f6301f20f8411340118e160652000c20b01ca03740008055000e10cc0d380bd0022136410984f30bc61994032806b1d0e037c8468bf502f216fc1d58ff280d7178c279866500ca136404184331c4a3afc06d858f072e0e942048407094201ac2df810c8427082c02a800101ba03940d38007017a004421980b705be1b9c5bd81c902bd004600386b7016e085413986a51e0a00448928e87048a04dc10940bd886604140e480bc834f082c07280dd000202dc06781a709ca09e426c8239010608d40ca82df0dcd09e60038279045a09ca13cc0b7000e1adc10a42139992335408d8212842b132c0b78007069a2dec60d86e71bbe1b746f1869d042a436c54b90fb212e1a4210ac21515cd09ce591910115d9082e07280dd000201540038a9b14b22bac27291011642082c4d08fb1085210ac0c3420b89b208e409e808304162c12122c4e515ce02fc1578ec0847310d40624235869a0d245654213933a023c54b41dd817e436c562418783922c6a072c0dd000201544e080e51282061c0ee8a0d1e0a457a0eec941000e27bc4e88321016e0d345bd86e71bc610cc2648651071610ac3c7418781ba282a072c0dd13a20004067825313c103760ee80dd030e139400080b7067e06546ef87070b0a0124072800705b2258a0eec18701ba139400080b7067e0bbc0ca418784be015407282651299039606e800101ca139405b833f032a1b9c6ef8707019e17dc0c340e581ca08e20d3c05501ca32720aad101147104f60a3827281cb033c00040dd81ba0394132893881cb098c28640dd800202dc00380e509ca0cfc0ca86e71bbe378c38380dd027a02640aa82590d9200541c589e482ab001c15b89cc827b139405b833f032a1bac3d48ddf0e0e1b9c6f18171000e033c12f89cd13b6272c18c830d1f1608d435d84c904fe1a3a083c38b13fd037600080cf01b9039602a89b90002033c0ee40998d4a112c2f2857b002f19141bc40018002026402a80e5210a3e8c00b8a25153a001c53f84cb22022a5c16f80f38f4a1b9c3a780e7836213fa00bc055013203948428fa308660004265801701ce03cc7d28fb31f621b6c2158ddf0f4212540d88b1d03922c8a079c055002e026400080e501ce42147d189a3000e260c193843309964404051899d0392266a073d0851f4610cc4aa8fb31f6210ac529849503922952072c0991536000404c801701ca13944d08fb31f6210a42158b1b092a072459040e58132015452c40018132001c4e88017128203948ac843313a227bc4a085e7220e1dbc0aa81b5199a00040738c7a81cb282c04cc09901e6012407240f381ca02642658017000e03cc842825f12e2258c15e810712d636ec0448ea9048a25a2083c4e50db61b746ef87a10e9e140c0d383b881e7005c12f896e81cb005c02a83d08133099400b825f1271014619d80f2802f01440728099002d03fe3ca81e50059005e09e805500a2039400b80ff1f46041c0af81f3869a132c16f87a50dce1d3c6058193034f121427f415f83e62c7209ec05500a2039400b80ff1f46001c4f789d1141a0c8408384c90146281207fc9c1020e02f60f98a528147126409e4099887e178c88383eb09461a9413c859f1f86182200bc0e5210a03942258051017a03fc00b815f00f20e3c2508ea9031242fc1f78099014611540d3415f863a132c02a86d709b2084c0af87191b76022433785b716a21a420afc45d0546001c13e849902bd0a8e12a8aa482bf13940af427d89962bcc464849906b5084e02a86d704260a8c5694213817e0a8c539827d04250a8e05f82458cc2077a00bc0e5089601441228079071e12847548189002e0fbc04c85f507d6069a122c0bd01fe015436b80070d6e091415182a504aa274a152c49909920e0a151c4e51396278c24c84c9027909164ed825513d503fe05e80fe847301548a540ff80aa327205ec0e500a2112c07f80fd00e21dc43684003817a000a072c0e500a2091411c84990aae2c6a150c499163a33dc57f423980a208e412284cb09ca13fc3a78de30dba001c26c86b70d3a02247a2853685130d340d4852282d30b940a68168848b0394505423980aa039452c4223863a088a072c0e500a208e412f855709322a8a11cc25f13b1088e26b84850e85077612a89ba837b126453041438932290a072c0e50992050a0d3c4a1215e0e840d54143848a088a072c0550e1902062db818880a301440728673054206f40a181a7000e02040038499162e169403c87770ee6)))) (q (q (q (ReplayFast.packedGroup 6 0x28c57e400f8002002461f8a130012001c88e80070002002461f89f70102003c24c84a305da06d46b78d590cce0b546b681db050e0d3c66c8cfb05f20b2c0a981f9192102060008009187e001c4fb84a305da06d421a875309321d2c6a7407d80fa00040048c3f00aa031406189c712ba02043aa40c58002002461f8055138e155c061c05514c2001c5248001001206d417684a30932046204ec0c5079101363ca8b768013000479d80091552013403ecf3b0001013600481e701f100fe6ef84892181003603e8e78801300240008007001a0cc420b803f009a027435785191e2644b468581a30992030c0738429085606d457790430b4a0762061c1b515ed027601f804d00120004006841706620bb4264891d1672039c26e8e19013a10ac6e98b2b023e12ac1f0846902d633dc0a68b10809b0004006833105da002402a8007148a01343578f13225a0734527404d80120154532403f80120004006833105da00fc0038987135e1abc789912d039a264a006c009007e000402a80070186013427280e3001a3ed47d886db0856377c1f486af1c9e1d5430f85b71f523f04566400d81c6132400686ab1435003619488170d5e0bb4073842b141e003484340e389ca28647da8fb30db6377c0f283e916723e0456b404d899229144e28a651f6a393c36e861f0d561d3c7d4804d0a0210ac09f40c392b226bc4c383210992030c35581d2818726bc27282ed01462694061800d8182187c31c81a68013002400680011f5212ac357800705da16941d4856b092a36646e681f51add003608d8001001a00fc003841701c60ca40f388c305222bf2071c00101c6001c4c5411b800200340a880e3866213746e9811301c5045e17680e586a21302006c0e5001a079c08b4119826e340208bc4e5000e27dc24a8fb2801b001c01f80e513160c844a484950019039602a8007149244044e3408d89ca18147d889e8801b131c08d81ae80131254000803f00aa001c0068331011a175c3578519069e44b400482ed098e114c07285511a42342c3a7828505061cca072c417098e02fc2a88b8b0e9a292c8318a3e8013105c0f38951131a00244c0408d807e00340008417000e023407285491665039602a8001007e0034003808d022e10ac0724117882e131c4448540811b09844c5400d807e056c2638055000e13842a8874d0e9e377c36e8de302da0c9c7d990db07e205fc4a88985022e0464051808d1d1e2ddc6f5862103a6260410b8f73001a0d2405f416d8aa21d3c6f1803f00aa001c23781e70aa21d346ef8e8f098e24f43fe89ed06522e2c14880bf1ee627e20adc1e702b504de78e8e9702d900fe0008f3b00023dec01f407d85f605e201fc1d503960c8403e800100aa001c2da91010992124c01f810989322caa01fc07909ca0bb4084858902d6044c09c8147026e00fc0be86db0dba377c3a785ff0321075602a859500f9072e003807d0377125457a41af89ca0ffc27f41a783aa1a3a0bcc0cf1e4905ce0ed8009143d01f60008f7b00023cec000807d02b6120419084e5099205cc88084ff0e9e378c34786911672189c1fc4173943213942a2415b8002120403e84e50992001c19484ff0e9e378c0f5869115fa0fe43128af482a3015411e413f82b6270a084c2ed0b1212ac03c913b02d604240a840eb83ce2c82073c4e50c0a06ea054c321036a02a2072c3c5095902f627180bc81bb1e74382808481ab26bc12e8ad680d729940f38a4880bf0794383401185ca1cc2000c01101ca13240358967000e29fc02a8a2500be00040f38a9701aa109c00a8a9505822a2a06ac0e515360046000805f01ba0044072806b00aa035421380e70ab216c481a40e789c2266c26480df893213fa06ac4dd02e6035206ec01100be0394035800109ba15444d08559164213cc0418b1b02523aa47918189085e11a43188e1301b9004606f874d1bbe017c27080e7210a02dc00840e78002017c06f874f1bc6039402a800714820c840f384c90d1e295430f8129084e1a94251847914a630cc24c81b51add037e3a68ddf00be039402a80df14b23a3c33b8eed1609017e075874d01ce01ac072805f12ce00042a88559152e109c54a40eb81ce039402a805f144a2a741a6806b12ce3e8c0008ddf0f420b140ca90c11f1629c405b81390b9e10cc32d8423039604fa073c05f01ca2a6a02fc00700aa000403580e51f4603ac0738179034e06bc264842703da128c09484dd02e6140427f84290542079409e87950652169c348861f0b6e11dc84684b908d2177c20f805f02d107b658e84c9085614020d7c00101ca03ac003805500d6039c0bc85511f46069c26e84f909922c8c1e5850109fe0b94219842b09262c5c220912b03ca1e542d3861f0b9606bc31c9093158906be2d282e50b9607b4187856f0359069e52084c90a0210ac52984270343079c52a417981ce3e8c3a6874f1bbe1e840bc81a102e20b145bd90c118163e2c05c857901e21324243872683431d3c6f1874d0f42137452084c90716356c52a861f0252128c213847708f2294c22884b908aa0e141ca842b0fa60b940d0839b055619920d0c4990ea21c943a68739228a08bc1e741798e9e378c3a68ddf01ce3e8c26e8a5b15da0b14264838b1ab62b2c591861f0252128c23b84790222043622a8395035e10cc23640e79f46) (ReplayFast.packedGroup 6 0x16dc2408f3b1e9a01a40048b770f2a1e84535804d98062942009c4d9065e0bb41b58301027e0c0c05582250746004c2b64003800203040014031840a139426585010e9e1b6407340038062021427280090996000400780e1009a030c00185b909fd018e05f91011589000e19584e502de1d343a78ddf0dba07748208b45069200bc0d4819300060652026c001015600c40048085083610d406180a1227216dc59484a309ca132c0268063054213fa026c4e500b60132059cddf0f4217045bd854d1f15016e172805a80c70d343a6874f1bbe1e840ca8f8b016e173c88383eb0a65016e1a68ddf0f4217040ca8f8b0e96152a018c0010182021402d8031001212ac03c80b3074e000427284cb001e038407a842d0e5e1db43c18495067e0c7408484391bd644542a98062821312ac03c80c3086a02ac19f90ff0e2e2c4417281351bd6445430f86270b6e3ac42de85371dde3e2c2d484b307222ce40d68233062100c602d8001018610d40558085067e00242728031021213cc08d82af032a02dc210842501f617b403883a48237000406180091656247408cc33f099612640ef866106b5042659c862b2202058c57e40318012021400080c300b603e4265871916a200c42828deb08ca042207cc0bf22022b5a07ac4e50012132c070850104b203d202dc001010a117489c85b7067e002418e84e509962ddc02d82d9087102ce19f831d09ca132c05982d101f1002e27984a30015017e018805f0801041605f910115b103d63a786dd0a0a1d346ef85031bc60cfc18e84e5099603fc6f580f508ca04ea07ac33f099603fc0f740a189e602ac21a84d9227201dc5fa85c30472083c21285ed04421da41858e7c810b000406080010142002404280f514aa000408282eb0d72154207ac001014202140558ea901062962042c0010142021410680f509c200240a6811b0232002207ac001010a083400480a109c205341048a6514c2292424d80f4829b055405f40858012000405580a11d5244e404185b709c2132c88a879d0e0a06f4042413f86660a5a08dc0090002292407a85570b290466880855714c903fe191874f1dbe1d5a07cc4cb035e0f1c64640f5867a09ba073c4e3099603d2071c32b07b9037611b8650818b138452d8a4b0dae09ba041c5c92272020a004c0010012030e2e4820d0156112c72240278b92009c03e80ab1de100260008009065e030c000800900d2076c197848105da3d344e3836b060203144fb8269143e0b5488f40c5852e05cc50c40c3852a029c0c2855b01ee047c039c0390e7500260008dd51416002403980c3138d002e172864b0e5217a42f683cd0aba002a061c4c909ca09ec00080ab018644e475485b714261a4c24c80dc8187079c50c4073a26a002450f913702ee076a004c00913ee0c7c06280bf018613cc272807305ce076a062c0011ece00044fb831303b6002467b8a1e81871324000833309f21acc50f8031092a171450c40c1815610d47664009800200244e340918c820242051c2dd0915025e1ab8ed4811b13347ba408388961cf2040d01b029d01f627e852a80ef13640414069865e33ea02bc0bf1565003e108800e808b09ec02b4039812e081a018c33d07050076224801c80131bb40104001807200c40008009001e011428b86ab15450116022803900620024007851709ca132c552806909fe2a8c16f80c280d31d3c16f8aa2802b10a4280874f0dba378c00a4045807200c40048055001e145c51340398062132c02a80010012003c00384a305da00e4270849903be1d3c6f1804506560b7c348868f088e2aba022cde30dba136451180450a660f6c0628d58808b438c51140318012000461f800f1e76276200ac1990a65003e004800f0a2e00041768009001e01f461f801500623ea4060861f0c5a18e435586af0992356c3ca8ddf0f420fa4605807713d500c600082ed0012003c2508c3f006200e450f4031800e00040048c3f00fa27dc190800f099210bc0c484a70b6e03fa00ac03100020bb4004800f00fa30fc00384c9127a01147d480c10c3e18e46ad87950f361e8437a8c0b12960054054893e80730d543548038808b00240008031187e2522018c00105da002400784a100f21cb40b58123088a0e3c72f83ef00d200c2007c08d00fa0204000800905da128c0078fb51c9e1d5436d861f0b6e377c3d083e9008a1abc33d863918161aac7e08ad2808b3ed436d8ddf07d213947d98ad11f020794599400f810201f40008009001e023425182ed0996001c4c284d901461abc02289ab002a264474786e70dba378c2c08533018b30cc0cc4045930a128c02281b50b02030c6b740a3801e26a4046c001001e01f404084cb0012128c1768007011a1abc2be861f1ab61e7438281de811b128c17684e50eba0c9c265898b0932028c0ef89b70e9e1aa48718d988103023400080090102001c25186af187e27c4022911a811b1324040807d09ca000400482ed0d5e128c2be861f1ab61e7438280de810300040048c3f142600040048c3f0992003c03e8949104a10ac073808d1f02287a007c0011e760004004800f06aa0bb425186a90b0618c4183400f800e002403e800f01022bc40da800105da128c0228d011666165c061c7a50dce06c2040c00f00fa002400384a3008a02040da84991a01020619384cb09ca)) (q (ReplayFast.packedGroup 6 0x11e000800312be132419b8551092a079c3a7856512a2378c320812705d63cec4a98f610de22552022c063008a139401f805b00be02fc023834d09920c9404580531bc615642808429094e0b7c4f140478002000c4f580470656078425186af05da2b4c060c42b02c9017e02d800100c601142728171007e0d241f480bb0dce377c375874d0f5215640608cf718961a5c31f863b0ba2132412e8b8b08fe1c9c02f85c903d227f42768a0480bf378c36e832b168a37ac5bb83d700bd03061f48ddf0e9a156437380010006172416f80c080d717240c4405b80c613240008045007e01ac2e4818900b60b7c045c4e501e5016e67b84c909ca24fc4a1843301be016c3a6406b8002000c4a585c900060b7c0c4874f03be26aa031c1250089014e19284e502e21d343a787a103ca06a46f186970d2a00b4347863f0c7616ac313853c808f000c4f580491595011601f811f008a011c026805313ca01240318001065e33dc7c18aba80a702fc15e80e6809b000c08289ea808f011408f84c9007e2e2c24a84c91716181421583e90dce1b7402386eb0f5213941a486970b9e10a424980010b92014c026405f8116154c158404d84ba33dc05d8c4b0c720fa43738de3140e2c0458b8deb0b4a0b9408140478006286c59680491f6a2c8c0f08aaa808b047c02280bf12f2440449d4045823e0114264803f008e25143ec800119ee264c17284ed133a017c08c8b510c0e038c4d2861f2169011e08f8047008b139400181d31362252c0038333055e1544747874f05b6266201fc03f008a28ec0268125138e132426c800314d60d2c27188590002128c03b8501174601ac3a7864114921b945284077885210ac06a406b865613241a584e30a02394c5d1874f0ba6174431d86dd1bc614cc0bf8deb08a2022c313852c809b00fc0018a6b09c62994000811f138e154403583e70e9e0ccc16d804c808b257401fc03f000e0ccc022807707d21b9c6ef86dd1bc61d342a8855901b633dc07c829708d609b429d40f987d2377c3a685510dce1b746f1855901b633dc00383331622097416d8b2100ba286206dc00700062ce4599812f026612841c790af0332287a03bc03f008a001c00189b719ee265c1368077027e26ba03bc003136e011e2a884670e9900fe03b804701b602fc67b8abf01722b5c17284a3024a27a401f8429026100fe264834d09ca2e8c280874d0e9e079401f85c121c62d7c6c840b9869a13940b884c7092a114c2b28c1b18fe1d9431f80b901e1039e05f81e713c9036e02380a380062b7a023c4c900ee0fa437587a901463e2c05d8c4b0dce181421580470ba2174c00781250c7610a46f180db15e21a2425340db9bc60d240b883250d1e1a4c1eb800a808f0fa437587a91f1617442e980bb1896377c3a686e71bc6003c2a8863b15ea24741928046814701dc0018afd0146132c2638a1f024a2ce2051c3e90dce1b740018b8b0c0a10ac599809b1d5202242ea8125143d026e0018495167101de4be898b00ee33dc264832503ce265c4d7800105ca38bc4a4805f13420d3c04d84990a2e26a204dc34909ca05c427f838718361d3411f877a80bf132402f4077800626da023c68f0d22002e313858a8007005c001800b0d06001c1af8df3008e08147128ebf0be20bac32486550cba3fa406d82511c6a41340b5404786660b7423d80a304da1c8c7b781b68007000c0cf800a80070004001898b008e002c03b89f700923f4c524407780160c5475f8eed02163ff2023c00302122baa005c0090006002c010814d000602fc005825d001600040238dd51292058c24a8499135e10dc4d440478016000c3be80be8017002400180210212132452c8003017e04240058b8b008e2baa005c1091341000e0058f69001601dc0a4809b0212000c00081e71fa626bc12e80f88137079c08f8149143101de0058109029203aa005c0170012002c75f8e250caa3bb42f884f3013609ec000820501ce01ac528811100ee036c0e340e780163afc32286490c723bb404d811f04f6053c02480e6829f138418c82bb0002079c08f893f13261f2434f81191321002e04d800b029b193c4ae40d583922982005c11f0016097402489e88017138418c82bb03ce053433081df01aa265c00589a8829b047c4a4409b802e0024084811f03ce13cc0a6835f1c4a3afc2f88eed0c72195404d8a550002044403b820501b611f204dca0b01362c120a6c109023e03ac52c84c9141626845648b8b0c0a126409dc429030d04d61318a2c8033006400041259c5e000208fcdd50001005e21986a5002d046e0f3899c82131c04000409b9d1e44447ab40178bc6005c2bf40198236047c29081090032026a08dc58d05360c0419b81850702374a084c4f5024a047c29082990d7d03d6191827b03661b7c82980f481fb0b541df40f58516391a073c1db138e15844fb40dd85aa0d243b14035887e00d406782188183062450a40a185fe1a5a042c1e521d20b4405e400980020024001832f05da0dac1808303067202ac112822b010a139405090eb018210a407e80b71fc60652060c00100060cbc28c82ed06d60c0c055822504560284875804500d200240428339099610d406e40a1801202140008003065e0bb41b58303015608ac19c84cb07da040405b8686810b0004001832f05da0dac18180ab0456) (ReplayFast.packedGroup 6 0x3c016826515d500b6007898a8053003c0dd80450992006427184ff0e9e0cac0168de31bd6003c2a9874d0f42002c60183f915c61e8c0144045801e047c4fb4029801e292200cc045001f0024007401589b2132c00a400f8002003c1768018801f003c0268055099613840058001040a016c2e480530682145487f80ff0d2a173c280863907c610a4306850b0e4216642cf86670d6a43b401482f7045217ac1c440538002002c007849909c2124c029808103e63784529405380021724005878d0b4a014a02dc05b0996126424a84e10926002c02f834102ee012407f850100c6020403b87a31619018e58887a314c9017e24c84930b72020458d405b893212540008493023e002c02d832f1e9a439c4ab808100bd016e26584e10002016c1a081770a2a43fc07f85cf077214041f186390852018c2e487210c1a16642cf85a50cce00a44d2855d1321018e4d780811351016e08f80630102266a02ac0010016147c02a804d001e126400580010926000c02d8081163a01245318de11665020626c84cb09c2005202dc055009a003c24a80010016000c591804914ce378404d4055809a132c007849909c2124c08f800303a626ac26c8015871e00540e4404d801e1264000800b009a015428f8001023e002c02d808100d628140bb89fd027a17242f3843301620eba040c11f14260c94040817703b6132408f800b085e1e8c25380e9138d020608f8a0a80b7000408f894300d6252202ac499092a000408f8a0f023e002c50c85a50b92014e2218ed0809b126424a8001023e000c50a8a1b00d6000c08f8a1e8043377c144400f80120084007804d09962f643a786dd1c8e378c87183db1bd6187c14084a301ea3402026c4e100160004102811f009a014c1a8832f099213fc3a687a11c72300c7a689be80a70134270811f0006132427f874d0f42300c0df8265127d01362708001023e002c0018a03099213fc3a687570f421c3c056851f037d00fe01f800a8033381c005400f80320084026800f04ca014a020c0d10081014e010805309460b9400584e3023e132427f874d21d227040a585c70289003e029811f064a1324007894080a70084023804d97b21d3c17284a321c6346a023c003023e2834132894a8043002c26480470042138c27f874d0e9e1d5c3d086dd0e1e013419185d521b6300c0448001005a438c2db81a51c2e2c02026c11f0992008427184ff0e9e378c3a687a1008e300c08340478992008427184ff008e00642a18001023e132401084e309fe1d3c02383231bc6002c153802d1bd6154c1fc87a300a5011e01084c9008e0c6400740478002047c0058549059e281a010c11f0006074c010804704ca09ca023c0210016000401fc32f06ee2f62010c11f0006079c50d401980160b3c000400f85b202f2005c00b001e00fc27a817501a60152005c00f1e76006402384e1001e00fc005802101ce0af4562834102ee43fc55d8f6b02960b9431c80810599011e005804c801f00fc02d800f0032011c01f800b0042027c1a0817713d22afc07f80bf03be2b4204fc00b1591011e005803f00422b5c15e89e8801f028c005c00b00b600fa005c09f04ba006404f8001007e13d4023802102ea030406984c9001e138c50588fb0016156409d85008183006404f8047099200fc01081e7001e0d2c27180eb140e23bc005850101821e9436e80ed1689030627a86970d2a300c2e78639160219945af80c080170c941a5874d0e9e1e846f186970d2a1a3c34885d30ba218ec00540c182963aca04fc019007e13d4010817500020304062809f01a710cc2e48702813f002401f802100020314251804702ee138c264834b1292265c07f8fb702960b9409e850101b2027c214812c818b00240008047007e00840bb84e303ce132427a834b135e1f644a289930a2a43fc07f835902960b942e785d30ba21a5428081df04ea19941f1863b085a26941cf872f0a3600a2060c0091282046c4d0843303ed02fe7db814b027a036406981ab07c21d82031c00912820af44ce4019803200fa023c03f008e016e1c68000808f00fc010811f008e0cf412e800909c2132413d800303a6252c07f8166808f00fc010800103ce047c0018a0d1646011c2e480030312057a023c003165100fe004803e808b000c57e403f808e011405f803f03ce28e402d89bb089e000401f8045008e253c05f85c903ce28e42ac8189146d016e0228047017e079c0928a38808f011c022803f0006000402d80c1018a172403185c90866423417686af0c2219e48778f2a80c7018c12e82df03121d3c2ac8a52818b00fc022804700b603041a584c9000224dc062895503c213b44ab895309321bba062c0010b920d2c27080c512a207a4137849912ad03161a580ff03be06244ab40c186961324000805f0b92030419781e109da1abc1b88303045602240628b450db61b743d0874f180615642a88b08818b091c37789be81831384031825d14aa15441f3874f1806014a031c25d1381014e02989c10dca293202fc4e1126e25642a881e707ce1d3c4a88c0306660b6c4a9405b8002011c022803f0006257c4e4832b00b6299c251825d14b60bb40f086af0182298a02dc001008a000c2a8849503ce1d3c0628a4b05da403a023c25b008d014e0d08a40808f011401f800312be0d2c023812512b1))) (q (q (ReplayFast.packedGroup 6 0x116403882770a6201d4258824f0732048c01e862d08ed004e0c580ab086a004c2ce901100f1004e0228075031601cc0558065086a14bc03f824f07323b34009804280ff011403a80730a5e0704038818b0156019401c84b300fe1d2c1788043065e0894184830306d602560ab815c80ff10d40228075096202ac039852f0382019421080cf00860cbc11282ed060901e605582fd086a1da42ce80ab01ce102a039c0ab086a040401c80ab1efe0324067843500e60ccc17e8065019a01e403a837b01d212d42db8095016a3d74204839d096613142e7871f228e05640a38157207a0a7c10f861f017a0d5403f80ed1a7e038c06181c31b49038e04080b304d60152061c3b3075902f60718362816b00e40558f7f019201d425a813e812b00e41bd80ab1efe0bf420c80b509b2115c12780951c7902d601c80ab1efe032403c837b019e10d4039839b01d216dc03a84b501860ccc03280cd07aa102425984c5228e04e40a38157053e187c000848100fe03b422980b50f2a1a2a05ac739091a13a4057407f80fe02f407580b481db125c0408055018a03ae195802c80e700e4095812106f601cc07d40e9886a02ac20591390e92039e7818fd081c70ccc170822104e20bac5aa409d85ae018a024c09d09520122000c0010eb5037e00085fa81b7000479740d980023e7206bc00113290356000897a81a7000453b40d18002249a063c001133d03160008b0a8183000458140bf800226b205ec001161d02e60008b1e816b000459b40b38002297a058c00114ad02be0008a68815300044ad40a580022c62051c0011311027e0008ae8813b000457c409b800225b204bc0011531022e0008aac810b000450440818002284203fc001142d01f6000894680ef000456d406d80022872031c0011625017e0008b2680b7000459d4057800226d202ac0011661014e00089a6809f0004567404d80022a82024c00103f62be2023c3410149011605584128087000400d8b250186006c020c001158e094c54c40278282063a00dc00100360db40138041143a2be4534871716263bb43ad4041845a006a013d1350037000400d836d019a009c57d89f515f2291c225820d150a010401f809305ca08c4059402780020db400d802700862872013c36d004e006c000836d2202083412f8aa68087440459a40278002097c12c89d7004e279a00dc00109460db4066801b14d2287457c86b3167613a46a182d90445006e21f80350946027426c807d003604f422b8123039e11dc23a862d05560de433585ee808300045238cf715c100fe273816f09a2024c6ef87a121822dec6058f8b0c7e121c395807f01e1008e01180011f9100c60008a9904c2267a011c001133e25b412a897a803300044bd8259133d00166b2836d00020064002819d148e2624011803115c233dc7828afa8063000402e8ae90372098c542402380022be400cc005022e00040118019000a00c401f80ef037201041318a2a808300040028019004600c401f81b9064a13a415d8263151d00fe00280ef1baa04d4000832509d20aec58940318002008c00c8005132a09a4169800901de256c88f8f051369008e00c82650002001401181b90032097c4b64023800200140048eed0bf500660008005001600c40008023000a375400580ef14ae00045818345028209a454c8f05164e19048698018804700040058005004600c630f8629163e04a425181111d3a043402740238002001400580b514ae3dcc59384e700621e541728357069a1e8434a86390ece44bc2348022806300046ea8a99001606d4346838b0b6e2c7c88e813d084e128c0948433211a02bc23481d102d1002e0008b24800b0db400080050016015c4bd8029800201b2005c001000a00a400580311aca176c57c40318002105c018806d0002256c4ca8cf7136900c60008f3b15f100b6832868e80530174005c0051aca00044c4825d15d10016002800b04ca0db4000800b04b225ea007c171064a09a417a8d148017003c7bc800a801f002c79d800e803302a437982b8801f00044cf8ac71baa4222005c36d000229a4000800b158e30fc20b8ad515ba0e2c3ca87a11806017455e400b8002002c61f8b248017000400480bb1baa17cc003838b0f2a377c68a805d1625002600089b2800f000459a400386ba065c0cd80d101ae12e425886588003002c0ce80010012001c00586190666000c0078019005200b470587a518061f4c1328952805b00a4000800b0c32047c00489c104ca24da014c001000e002c30c811f00120064264800f066633dc0458e0b127e09944fd40198002001c189800a802b010c063400f8002002400580070c320ccc001800f1c161b9c189801512be099452d401580020024005861900063a3c4cc8049160d003e00080090016186402340018012002c000851f005200640058001009a00546f082650002003c0058231148200c405c842908562b9c0e48ae4802b00a4270800f005a1d345ec855103be124c4c38015130900b6007804d0052132c4c183410656138400c800b000208143d08c031ed60ba44c086390b9e0d5c1728085012e0934897804112a100a600580010a3e003c08f893d04ca27ba00cc02d0052003c0058001065e00647a68045007e439c24980810285013608f8003001e002c4c689f915da01240ce8a4a805b) (ReplayFast.packedGroup 6 0x361b6800d04ca014a006c00100360bac0068017001200ac00a802100260132010c0b304aa013c01f8f7300a9005e00680b3002e33dc04c8054801b003400b401b86ca006c12c825f009e1134026401784b2013a00ac081095207ec04040118d5a018421e4009961a10ec0624003801200441c68001002a031c06b82d700fa00240088015002e015c06380d70042028c134828f017e0064268831d0006187c01640038946043c0014021801200442578018802f005c06a847100010056834800880230004008901b0011004600480d500460d4c17686af06de0ec417c80a30e8a019c06b4009802201f402b80a9001203540138021002a00fc04d401580ae031c199871b002a1acc5f4821b005d005600a802f85ae035a010c0c7065613440b780a30062011c2c283c10e0e00bc08a80208063028c16c80c6804f3cec0004009802e3cec004401784620062008c0170001003e058809f010a44f405c400d87ea032c7bb400b84ca00c2003c6af0003002c17680010012001c06f40018002018c01c804904d200340138033080a092c00880af016e0d7c1a282490402003a006c00100c6002c175804904d200342f8801180160b44000806300b60044742403985d6002a019c03900ed009e01980010016009c0eb80af00ee018c17580dd009100ce0008063004e120c0578345038a002c168801105da0bac024803304d20ad437c8de30089009e0e2800b05a20004031805b001a0244008c00100c604e40a08555015d003600880768017012c0068043000f00a401380af01c20004031800b0092001413482d300da0a3c0a48006804f03840008063001600a4024800505a6060c036400d8012010c89a803d0096009c057806d001a0124005805104be022c199871a80a3012c034800a807b012c00580010139009e02e800d8096002c18f800100c60cec021826905a60034036803d011601143ca825500ee0d7c24180af02e21bf41008026807b000403180a7227e0cdc0c2803d000d0036005816f0002018c028800c80971204021c00100c6016c025800918061eac38780430002018c0058029015a0122021c05b00960014038806500ee0d7400080630012300c3d28de30dba01b485d8e0706d60124045831704d2023c79084d10d1e001c0c08287008501c6000806319ee02ba032c04b00120004031805b18061e9c37d864101fa00a4024404b80ca0004031805b068e300c3d286dd1bc601c403b861901ca381c024868900da022c134838b02de13445bb8deb000e1aec0258217015e0604143856680e30034000806300b6300c3d28de30dba01941a3820306523dec036816f09a22ddc6f586bb06fa187c1338049065a0a7c089821d03010196005806500d301dc00982550115019602d84e70002018c320800b1ed61e94032806d0036403c02d800b00ca01b4118808b007e0674057406589ce000403186411ed61e946f1804500bb1764024404587162f84003403980260172008c05d0026096c004400d8026022a000c00100120034005825d008a01da000c03900da000483480af001a002c0248011000e0e2c3cf870f0e2900e6006800102f600ca006c039001a01dc034805d84a6022a01cc03900ba01b201cc00901b641a4057800100920b9406886a900b6134401c807721d2439c36d8fa5011500e67a180bb04ae1b9c7088de30ba2174c5bb8deb0aa63ac431185288067006c0054001805200241728001005601b2000c029001200cc005826d05ca0004057833f00ca00e4038805b09d643045bd8c0b0d2e04e431c8025047601da000c029001200cc005800100ee01cc1a0819f00b501ce014800904da0b9400080770072067c02d84e7014100060148009006608c400040398f4a1e8401c407180520024019800b04da0b947f0802b015e01b419f83df02720634032c6e71bbe00e630d80930666022a019c0330d520902019c05b00662edc0574033823a3dec036401f805200e2006c2cf1bb6007c171800d0abe019432e8137006633e2032cd9b03fa07c464f8e971ab9007e00f835105a2130400686391bb6192c79d804900b602bc60587a521c601b2006c2e3001a0d5c73c82f905920b2c121808707b21d9c1bd80f6808b3bb406f4039813e00e4042401981b20062004c0650e12002402284bd129101160048045097e2572032c009008a25742788065136e1a9c1b083b50d41019603289a1063e0d041b3807105ae265a038c04512ba3cc400440658efe0022022c00909aa002479a800512922684032836500e2002488089af008a26dc2778f850e2e265a032c4d10656012403286dd1bc62d143488089043a16dc4b78ef104b225f2032c33f00121b9c274819300ca26dc20e8edc80cb0d940324071801201c435389b680e300243588065808a26bc88080491342195c19980651fb21c6c383846712f901961a684eb05a2403c3d286e70aea1a54860897d055a0c4c4cb40459342134467b8997008a012417280650db61c1c3ca8e4721c21612032c46721d225f2022ccf7132e09b423581ff027e30da021c02d1d0a187c09c84a3000500f6089808c8073440405c402b84da3cfc0938bf1066a00aa009c039008a0dec00984590d0a02ac17e818b010601cc01e84c300e209dc04a853f0a72019421a83a5084214740678043065e15cc1b5403d86f6)) (q (ReplayFast.packedGroup 4 0x33dc02f8f050001001e25584a9004e12a4007800b0946001c070800d04ca02e4314809e800f001c644400f8926038430f84a9001a00142518265010a02e414e809e801712a4251816102b2002400280e1001a002c00c801504ca003a00ac20501c20d5c30b907304ea0be403d82c7059600dc01d85910cba08a40f180da801f003c0604009801210ec00a4009802e067400440178efe00560008f3b033a0362003c06f000d002e070800a800b0384002401184be0964069400d8052000a004c26504b62b22001c0050005001e0068007014a10c426a800905262c72004c00d000e0294004849d001a001c052800909a63d4c58d4009800e0034004801714a50026003800d162e0074004801b002a00444cd80210272008c3d286e71e862b0c6058639004a197a011c007001a2c5c00e800900360054008899b099e1b747d28a950036003400386dd0cd20ccc16e826d0c360052010c007001a2c5c00e800900360054008899b099e430437386dd1f4a19a43728a94803b114c2758007001a02943208e8f02821a6437485cf0d8212441cd83fa80230074003800d014a004458d401d80360054003800d14a612ec05240079d321ac4003401b803a000400d801d1baa0134357805904a6013a00ec77f00370034052801d0009005e05283fd1635) (ReplayFast.packedGroup 2 0x309520002001c1fb0003000400380050026000a003cf3b000e001401a8002800f00440204005800a001c0fd400580023cec06c8265000203840028085001202c400582e5000e3c1400f805f21d21b6c3ca8093208237ac04b81130c3e01ac0888eea8017099400480c10162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27290 : (runProg 6 (evenMask 217) (s27290,get4 s27290 0) p27290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h43 h56 h62 h64 h76 h80 h84 h102 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4139,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,(R Z5134 u56 56),Z1042,Z1042⟩,⟨(R u102 Z1968 102),Z6380,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2877⟩,⟨⟨(R u65 Z221 65),Z4343,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,Z5433,Z1317,Z1317⟩,⟨(R u43 Z2197 43),(R (R Z6783 u16 16) u80 80),(R u43 Z2197 43),(R u43 Z2197 43)⟩,(R u124 Z3104 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4550,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1489 93),Z5656,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7404 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3595⟩,⟨⟨Z696,Z4826,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6078,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7596 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4171,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,Z5208,Z1139,Z1139⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6446 u64 64),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R u62 Z2952 62)⟩,⟨⟨Z284,Z4402,Z284,Z284⟩,⟨Z1357,Z5468,Z1357,Z1357⟩,⟨(R u76 Z2283 76),Z6839,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3261⟩,⟨⟨(R u76 Z488 76),(R Z4660 u56 56),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),(R Z5734 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3645⟩,⟨⟨Z830,(R Z4855 u56 56),Z830,Z830⟩,⟨(R u103 Z1798 103),Z6212,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2666,(R Z7731 u64 64),Z2666,Z2666⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4206,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨(R u102 Z2067 102),Z6548,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u43 Z3018 43)⟩,⟨⟨Z328,Z4452,Z328,Z328⟩,⟨Z1394,Z5531,Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R Z6880 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3333⟩,⟨⟨(R u43 Z531 43),Z4757,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨(R Z933 u84 84),Z5062,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1831,(R (R Z6310 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2764,(R Z7793 u64 64),Z2764,Z2764⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4250,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z5273 u56 56),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2150,Z6624,Z2150,Z2150⟩,(R u124 Z3086 124)⟩,⟨⟨Z353,Z4496,Z353,Z353⟩,⟨(R u76 Z1445 76),Z5593,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7245,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3456⟩,⟨⟨(R u76 Z611 76),Z4799,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1595 93),Z6004,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z7524,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3773⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5104,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1859,(R (R Z6338 u16 16) u80 80),Z1859,Z1859⟩,Z2820,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4144,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1077 93),Z5143,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z6398 u64 64),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,Z2887⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨Z1327,Z5442,Z1327,Z1327⟩,⟨(R u43 Z2209 43),(R (R Z6790 u16 16) u80 80),(R u43 Z2209 43),(R u43 Z2209 43)⟩,(R u62 Z3175 62)⟩,⟨⟨(R u65 Z434 65),Z4564,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),Z5665,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R (R Z7409 u16 16) u80 80),Z2467,Z2467⟩,Z3615⟩,⟨⟨(R Z720 u80 80),Z4833,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z6112 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),(R Z7622 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4175 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),Z5215,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,Z6504,Z2030,Z2030⟩,(R u62 Z2965 62)⟩,⟨⟨(R u102 Z288 102),Z4419,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1363,(R Z5490 u56 56),Z1363,Z1363⟩,⟨(R u124 (R u76 Z2287 76) 124),(R Z6847 u64 64),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u76 Z498 76),(R Z4694 u56 56),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5749 u56 56),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4864 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨Z2681,(R Z7740 u64 64),Z2681,Z2681⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R Z5243 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z2071 102),Z6576,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u103 Z333 103),Z4465,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1408,(R Z5538 u56 56),Z1408,Z1408⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3373⟩,⟨⟨(R u76 Z543 76),(R Z4764 u56 56),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1567 29),Z5974,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3741⟩,⟨⟨Z962,Z5072,Z962,Z962⟩,⟨Z1835,(R (R Z6316 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u102 Z2776 102),(R Z7807 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z4001⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4316,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R Z5303 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,(R Z6650 u64 64),Z2157,Z2157⟩,(R u124 Z3090 124)⟩,⟨⟨(R u24 Z363 24),Z4512,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u124 Z1452 124),Z5603,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7280,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩,⟨⟨(R u76 Z615 76),Z4803,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1645,Z6016,Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R Z7538 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩,⟨⟨(R u20 Z998 20),(R Z5111 u56 56),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1863,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1863,Z1863⟩,(R u103 Z2827 103),(R Z4036 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨(R u103 Z2009 103),Z6416,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2892 u88 88)⟩,⟨⟨Z264,Z4367,Z264,Z264⟩,⟨Z1335,(R Z5450 u56 56),Z1335,Z1335⟩,⟨(R u43 Z2215 43),Z6799,(R u43 Z2215 43),(R u43 Z2215 43)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z455,(R Z4576 u56 56),Z455,Z455⟩,⟨(R u93 Z1497 93),(R Z5689 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,(R (R Z7415 u16 16) u80 80),Z2475,Z2475⟩,Z3620⟩,⟨⟨(R Z746 u16 16),Z4839,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1750 102),Z6146,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),Z7698,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5222,Z1148,Z1148⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6528,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u102 Z292 102),Z4425,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1376,Z5510,Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R Z6855 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z502,Z4707,Z502,Z502⟩,⟨(R u93 Z1529 93),Z5782,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4888,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,Z6288,Z1823,Z1823⟩,⟨(R u113 Z2708 113),Z7748,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3979⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4227,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,(R Z5254 u56 56),Z1200,Z1200⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,Z3043⟩,⟨⟨Z340,Z4470,Z340,Z340⟩,⟨Z1413,(R Z5547 u56 56),Z1413,Z1413⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7188 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3390⟩,⟨⟨(R Z564 u107 107),Z4771,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1581 93),Z5986,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z7495,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3761⟩,⟨⟨(R Z984 u84 84),Z5091,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1846,(R (R Z6322 u16 16) u80 80),Z1846,Z1846⟩,Z2802,Z4007⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4322,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z6668,Z2177,Z2177⟩,(R u124 Z3095 124)⟩,⟨⟨Z383,Z4527,Z383,Z383⟩,⟨(R u29 Z1473 29),(R Z5613 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3559⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4812,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,Z7554,Z2575,Z2575⟩,Z3814⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5117,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1867,Z6358,Z1867,Z1867⟩,(R u103 Z2833 103),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1107 24),(R Z5174 u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2021 103),Z6428,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u102 Z277 102),Z4377,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u43 Z2247 43),Z6812,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3237 u61 61)⟩,⟨⟨Z477,Z4655,Z477,Z477⟩,⟨(R u29 Z1501 29),Z5712,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2485 u80 80),(R (R Z7435 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3637⟩,⟨⟨(R Z772 u80 80),Z4848,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1762,Z6192,Z1762,Z1762⟩,⟨(R u124 Z2659 124),(R Z7717 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4197,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1155 24),Z5228,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2063 103),Z6540,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2999⟩,⟨⟨Z302,Z4432,Z302,Z302⟩,⟨Z1383,Z5522,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3321⟩,⟨⟨Z512,Z4753,Z512,Z512⟩,⟨Z1553,(R Z5849 u56 56),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩,⟨⟨Z927,Z5058,Z927,Z927⟩,⟨Z1827,(R (R Z6300 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u62 Z2743 62),(R Z7775 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4237 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5264 u56 56),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u109 Z2128 109),Z6602,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u103 Z344 103),Z4486,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u20 Z1424 20),Z5571,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7208,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3428⟩,⟨⟨(R u76 Z600 76),Z4777,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1591 93),Z5994,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z7515,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3765⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5098 u56 56),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1850,(R (R Z6330 u16 16) u80 80),Z1850,Z1850⟩,(R u103 Z2816 103),Z4021⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4331,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1304,(R Z5427 u56 56),Z1304,Z1304⟩,⟨Z2186,(R (R Z6733 u16 16) u80 80),Z2186,Z2186⟩,(R u124 Z3099 124)⟩,⟨⟨(R Z401 u80 80),Z4536,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5643 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z7400 u16 16) u80 80),Z2435,Z2435⟩,Z3574⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4819,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6044 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z7582,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3821⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z5126,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6366,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2869,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4140,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1044 29),Z5137,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1969 102),Z6382,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2878⟩,⟨⟨(R u65 Z226 65),Z4344,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z5436,Z1321,Z1321⟩,⟨(R u43 Z2198 43),(R (R Z6785 u16 16) u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z406,Z4551,Z406,Z406⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7405 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3596⟩,⟨⟨Z715,Z4827,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z7605,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6494,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u62 Z2953 62)⟩,⟨⟨Z285,Z4403,Z285,Z285⟩,⟨Z1358,(R Z5469 u56 56),Z1358,Z1358⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6840,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3263⟩,⟨⟨(R u76 Z489 76),Z4671,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1506 29),Z5737,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4858,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1810 103),(R (R Z6234 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 Z2668 124),Z7733,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4207,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5237,Z1193,Z1193⟩,⟨(R u102 Z2068 102),Z6570,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R Z3021 u60 60)⟩,⟨⟨Z329,(R Z4453 u56 56),Z329,Z329⟩,⟨Z1395,Z5532,Z1395,Z1395⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6882 u64 64),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3337⟩,⟨⟨(R Z533 u12 12),Z4758,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1564 29),Z5968,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩,⟨⟨Z934,Z5063,Z934,Z934⟩,⟨Z1832,(R (R Z6312 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u102 Z2770 102),(R Z7795 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4251,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1215 24),Z5276,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2151,Z6632,Z2151,Z2151⟩,(R u124 Z3087 124)⟩,⟨⟨(R u24 Z356 24),(R Z4498 u56 56),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u124 Z1446 124),(R Z5594 u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2385 45),(R Z7247 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3458⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4800,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1604,Z6006,Z1604,Z1604⟩,⟨(R u113 Z2553 113),(R Z7530 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3774⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5105,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1860,(R (R Z6342 u16 16) u80 80),Z1860,Z1860⟩,(R u103 Z2821 103),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4145,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1082 93),(R Z5144 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6406,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R Z2889 u88 88)⟩,⟨⟨Z249,(R Z4354 u56 56),Z249,Z249⟩,⟨Z1328,Z5443,Z1328,Z1328⟩,⟨(R u43 Z2210 43),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4571,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),Z5667,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3616⟩,⟨⟨(R Z721 u80 80),(R Z4834 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z7631 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),Z5217,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,Z6508,Z2048,Z2048⟩,(R Z2970 u60 60)⟩,⟨⟨(R u102 Z289 102),Z4420,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1369,Z5493,Z1369,Z1369⟩,⟨(R u124 (R u76 Z2288 76) 124),Z6848,(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,Z3299⟩,⟨⟨(R u76 Z499 76),(R Z4695 u56 56),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5770 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2504 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4867,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z6252,Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z7741,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3886⟩⟩,⟨⟨⟨Z87,Z4212,Z87,Z87⟩,⟨(R Z1197 u88 88),Z5246,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z2072 102),Z6578,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u124 Z3032 124)⟩,⟨⟨Z334,Z4466,Z334,Z334⟩,⟨Z1409,Z5541,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R Z7008 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩,⟨⟨(R u76 Z544 76),Z4767,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1568 29),Z5976,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3756⟩,⟨⟨Z979,Z5088,Z979,Z979⟩,⟨Z1836,(R (R Z6318 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u102 Z2779 102),Z7818,(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4317,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,(R Z5309 u56 56),Z1278,Z1278⟩,⟨Z2159,(R Z6652 u64 64),Z2159,Z2159⟩,(R u124 Z3091 124)⟩,⟨⟨(R u24 Z365 24),Z4515,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5604 u56 56),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2398 45),(R Z7291 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3465⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4806,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6020,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z7546,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3810⟩,⟨⟨(R u20 Z999 20),Z5114,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1864,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1864,Z1864⟩,(R u103 Z2829 103),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1098 24),(R Z5153 u56 56),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2010 103),Z6420,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2893⟩,⟨⟨(R Z270 u38 38),Z4368,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1344,Z5453,Z1344,Z1344⟩,⟨Z2242,Z6800,Z2242,Z2242⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z459,Z4587,Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z5698 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2478,(R (R Z7417 u16 16) u80 80),Z2478,Z2478⟩,Z3632⟩,⟨⟨(R Z747 u16 16),Z4842,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1751 102),Z6148,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),(R Z7704 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1149 24),Z5223,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6534,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u102 Z293 102),Z4426,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1380,Z5516,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z504,(R Z4718 u56 56),Z504,Z504⟩,⟨(R u93 Z1531 93),(R Z5785 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨Z883,(R Z4894 u56 56),Z883,Z883⟩,⟨Z1824,(R (R Z6294 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R Z7753 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4228,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5258,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6592,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,(R Z3051 u107 107)⟩,⟨⟨(R u103 Z341 103),Z4471,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1414,Z5550,Z1414,Z1414⟩,⟨(R u109 Z2356 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3417⟩,⟨⟨(R u76 Z593 76),Z4772,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1582 93),Z5988,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z7497,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3762⟩,⟨⟨(R Z985 u84 84),Z5092,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1847,(R (R Z6324 u16 16) u80 80),Z1847,Z1847⟩,Z2805,Z4010⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4326,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1292 93),Z5421,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,(R Z6672 u64 64),Z2183,Z2183⟩,(R u124 Z3096 124)⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨(R u29 Z1475 29),Z5616,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7319 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3563⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4813,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6028 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z7556 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3816⟩,⟨⟨(R u20 Z1003 20),Z5120,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1868,Z6360,Z1868,Z1868⟩,Z2835,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1108 24),Z5177,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2022 103),Z6430,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨Z1354,(R Z5460 u56 56),Z1354,Z1354⟩,⟨Z2253,(R Z6817 u64 64),Z2253,Z2253⟩,Z3258⟩,⟨⟨Z478,Z4656,Z478,Z478⟩,⟨(R u29 Z1502 29),(R Z5713 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2486 u80 80),(R (R Z7437 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3639⟩,⟨⟨(R Z773 u80 80),Z4849,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,Z6200,Z1765,Z1765⟩,⟨Z2660,(R Z7722 u64 64),Z2660,Z2660⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1158 24),(R Z5231 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2064 103),Z6542,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u43 Z3011 43)⟩,⟨⟨Z308,Z4442,Z308,Z308⟩,⟨Z1384,Z5525,Z1384,Z1384⟩,⟨(R u109 Z2320 109),(R Z6868 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3323⟩,⟨⟨Z524,Z4754,Z524,Z524⟩,⟨(R u29 Z1554 29),(R Z5865 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3718⟩,⟨⟨(R Z930 u84 84),Z5059,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1828,(R (R Z6306 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u62 Z2752 62),Z7776,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4238 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5267,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2133 u107 107),Z6604,(R Z2133 u107 107),(R Z2133 u107 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u103 Z345 103),Z4487,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1440,(R Z5577 u56 56),Z1440,Z1440⟩,⟨(R u109 Z2362 109),Z7212,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3451⟩,⟨⟨(R u76 Z601 76),Z4779,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1592 93),Z5996,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z7516,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3767⟩,⟨⟨(R u20 Z991 20),Z5101,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1851,(R (R Z6334 u16 16) u80 80),Z1851,Z1851⟩,Z2817,Z4022⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4332,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨Z2187,(R (R Z6779 u16 16) u80 80),Z2187,Z2187⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z402 u88 88),(R Z4537 u56 56),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1486 93),Z5646,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u64 64),(R (R Z7401 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3575⟩,⟨⟨Z671,Z4821,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z7585,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3823⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z5127,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u102 Z1962 102),Z6368,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2871,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),Z5138,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1970 102),Z6384,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2880⟩,⟨⟨(R u65 Z232 65),Z4350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨(R u43 Z2199 43),(R (R Z6786 u16 16) u80 80),(R u43 Z2199 43),(R u43 Z2199 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z408 1),Z4552,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R Z5659 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7406 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R Z718 u80 80),Z4828,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z7617 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4173 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),Z5211,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6496,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u62 Z2963 62)⟩,⟨⟨(R u102 Z286 102),(R Z4406 u56 56),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1359,Z5472,Z1359,Z1359⟩,⟨(R u124 Z2285 124),Z6841,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u76 Z496 76),Z4672,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5743 u56 56),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2499 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4861,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1815 u107 107),(R (R Z6236 u16 16) u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u124 Z2671 124),Z7734,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4208,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z5240,Z1194,Z1194⟩,⟨(R u102 Z2069 102),Z6572,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u103 Z330 103),(R Z4454 u56 56),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1406,Z5535,Z1406,Z1406⟩,⟨Z2329,(R (R Z6938 u16 16) u80 80),Z2329,Z2329⟩,Z3339⟩,⟨⟨(R u76 Z539 76),Z4761,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1565 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3737⟩,⟨⟨Z936,Z5066,Z936,Z936⟩,⟨Z1833,(R (R Z6313 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u102 Z2772 102),Z7797,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5294 u56 56),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2152,Z6644,Z2152,Z2152⟩,(R u124 Z3088 124)⟩,⟨⟨(R u24 Z359 24),(R Z4500 u56 56),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5598,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 Z2386 45),(R Z7256 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3460⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4801,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z7532,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5108,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1861,(R (R Z6344 u16 16) u80 80),Z1861,Z1861⟩,Z2822,(R Z4034 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4146,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z5147,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6408,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R Z2890 u88 88)⟩,⟨⟨Z255,(R Z4356 u56 56),Z255,Z255⟩,⟨Z1329,Z5447,Z1329,Z1329⟩,⟨(R u43 Z2211 43),Z6793,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4572,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),(R Z5668 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2472,(R (R Z7412 u16 16) u80 80),Z2472,Z2472⟩,Z3618⟩,⟨⟨Z722,Z4837,Z722,Z722⟩,⟨(R Z1737 u38 38),Z6126,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),Z7690,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4186,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z5218 u56 56),Z1146,Z1146⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6510,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,(R u124 Z2975 124)⟩,⟨⟨Z290,Z4422,Z290,Z290⟩,⟨Z1370,(R Z5499 u56 56),Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6849,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u76 Z500 76),(R Z4696 u56 56),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1527 93),Z5773,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4884,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z6268,Z1821,Z1821⟩,⟨(R u49 Z2687 49),Z7742,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3923⟩⟩,⟨⟨⟨Z88,Z4215,Z88,Z88⟩,⟨(R Z1198 u88 88),Z5247,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2073,Z6580,Z2073,Z2073⟩,(R u124 Z3034 124)⟩,⟨⟨(R u103 Z335 103),Z4468,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1410,Z5544,Z1410,Z1410⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3384⟩,⟨⟨(R u76 Z546 76),Z4769,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1569 29),Z5978,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z7490,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩,⟨⟨Z980,Z5089,Z980,Z980⟩,⟨Z1838,(R (R Z6320 u16 16) u80 80),Z1838,Z1838⟩,⟨(R Z2782 u126 126),(R Z7822 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4003⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5418,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,Z6656,Z2161,Z2161⟩,(R u124 Z3092 124)⟩,⟨⟨(R u24 Z369 24),Z4516,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5607,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7293 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3467⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4808,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1654 u88 88),Z6022,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),Z7549,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3811⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z5115,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1865,Z6350,Z1865,Z1865⟩,(R u103 Z2830 103),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1099 24),Z5156,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2011 103),Z6424,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z275,Z4374,Z275,Z275⟩,⟨Z1347,Z5454,Z1347,Z1347⟩,⟨(R u43 Z2243 43),(R Z6805 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z465,Z4588,Z465,Z465⟩,⟨(R u93 Z1499 93),(R Z5704 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2483 u80 80),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3633⟩,⟨⟨(R Z748 u16 16),Z4844,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1755 102),Z6154,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2628,Z7705,Z2628,Z2628⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4195,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1152 24),Z5224,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6536,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u124 Z2988 124)⟩,⟨⟨Z294,Z4427,Z294,Z294⟩,⟨Z1381,(R Z5517 u56 56),Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z6857,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨Z505,(R Z4720 u56 56),Z505,Z505⟩,⟨(R u93 Z1532 93),(R Z5843 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩,⟨⟨(R u20 Z894 20),Z4897,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1825,(R (R Z6296 u16 16) u80 80),Z1825,Z1825⟩,⟨(R Z2731 u101 101),Z7769,(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4234,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),Z5261,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),(R Z6597 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u103 Z342 103),Z4472,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1415 20),Z5567,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3418⟩,⟨⟨(R u76 Z595 76),Z4773,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1583 93),Z5990,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z7498,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩,⟨⟨(R Z986 u84 84),Z5095,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1848,(R (R Z6326 u16 16) u80 80),Z1848,Z1848⟩,(R (R Z2810 u39 39) u56 56),Z4011⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4327,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1293 93),Z5424,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R (R Z6716 u16 16) u80 80),Z2184,Z2184⟩,(R u124 Z3097 124)⟩,⟨⟨Z392,Z4534,Z392,Z392⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5634 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7376 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4814,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6030,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z7565 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3818⟩,⟨⟨(R u20 Z1004 20),Z5122,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1869,Z6362,Z1869,Z1869⟩,Z2867,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1111 24),(R Z5183 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2023 103),Z6434,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2942⟩,⟨⟨(R u102 Z282 102),Z4380,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1355,Z5463,Z1355,Z1355⟩,⟨(R u124 Z2280 124),Z6833,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3259⟩,⟨⟨(R Z483 u12 12),(R Z4657 u56 56),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1503 29),Z5716,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2487 u80 80),(R (R Z7438 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3642⟩,⟨⟨(R Z774 u80 80),Z4852,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1788 u39 39),Z6206,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2662 124),(R Z7726 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z5234,Z1161,Z1161⟩,⟨(R u103 Z2065 103),Z6544,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3012⟩,⟨⟨Z314,Z4450,Z314,Z314⟩,⟨Z1385,Z5527,Z1385,Z1385⟩,⟨(R u109 Z2321 109),(R Z6873 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3326⟩,⟨⟨(R u43 Z525 43),Z4755,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1555 29),Z5956,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3719⟩,⟨⟨(R Z931 u84 84),Z5060,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1829,(R (R Z6308 u16 16) u80 80),Z1829,Z1829⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7781 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4239 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1209 24),Z5270,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2136,Z6608,Z2136,Z2136⟩,(R u124 Z3084 124)⟩,⟨⟨(R u103 Z346 103),Z4488,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u76 Z1442 76),Z5580,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7216,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3452⟩,⟨⟨(R u76 Z605 76),(R Z4780 u56 56),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1593 93),Z6000,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R Z7521 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3769⟩,⟨⟨(R u20 Z992 20),Z5102,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1854,(R (R Z6336 u16 16) u80 80),Z1854,Z1854⟩,Z2818,Z4023⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4341,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,Z5431,Z1310,Z1310⟩,⟨Z2188,(R (R Z6780 u16 16) u80 80),Z2188,Z2188⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4538 u56 56),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1487 93),(R Z5649 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2457 u16 16),(R (R Z7402 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩,⟨⟨(R Z694 u16 16),(R Z4822 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7587 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3825⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5128,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u102 Z1963 102),Z6374,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2872,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4143,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z5141,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6394,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,Z2883⟩,⟨⟨(R Z244 u101 101),Z4351,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1323,(R Z5439 u56 56),Z1323,Z1323⟩,⟨(R u43 Z2205 43),(R (R Z6787 u16 16) u80 80),(R u43 Z2205 43),(R u43 Z2205 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z414 1),Z4563,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1492 93),Z5662,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2466,(R (R Z7408 u16 16) u80 80),Z2466,Z2466⟩,Z3614⟩,⟨⟨(R Z719 u80 80),Z4831,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1733 u38 38),(R (R Z6110 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),Z7620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),Z5212,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6500,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u62 Z2964 62)⟩,⟨⟨Z287,(R Z4408 u56 56),Z287,Z287⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨(R u76 Z2286 76),Z6842,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u76 Z497 76),(R Z4693 u56 56),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1508 29),Z5746,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2500 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4863,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z6238,Z1818,Z1818⟩,⟨(R Z2677 u84 84),Z7735,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),Z5242,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z2070 102),Z6574,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u124 Z3029 124)⟩,⟨⟨Z331,(R Z4456 u56 56),Z331,Z331⟩,⟨Z1407,Z5537,Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨(R u76 Z541 76),Z4763,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1566 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3739⟩,⟨⟨(R u20 Z941 20),(R Z5069 u56 56),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1834,(R (R Z6314 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2773,(R Z7802 u64 64),Z2773,Z2773⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z5297,Z1254,Z1254⟩,⟨Z2156,Z6648,Z2156,Z2156⟩,(R u124 Z3089 124)⟩,⟨⟨Z360,Z4510,Z360,Z360⟩,⟨(R u76 Z1451 76),Z5601,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7264 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4802,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6012,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z7533,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩,⟨⟨(R u20 Z997 20),Z5110,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1862,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1862,Z1862⟩,(R u103 Z2823 103),(R Z4035 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,Z5150,Z1091,Z1091⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6412,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R Z2891 u88 88)⟩,⟨⟨Z261,Z4366,Z261,Z261⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨(R u43 Z2212 43),Z6795,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4575 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z5688,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,(R (R Z7413 u16 16) u80 80),Z2473,Z2473⟩,Z3619⟩,⟨⟨(R Z745 u16 16),Z4838,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u102 Z1749 102),Z6136,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2615 113),(R Z7696 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4187,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z5221,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6512,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u102 Z291 102),Z4424,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1374,(R Z5505 u56 56),Z1374,Z1374⟩,⟨(R (R u45 Z2312 45) u61 61),Z6850,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u76 Z501 76),Z4706,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1528 93),(R Z5779 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3690⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4885 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z6272,Z1822,Z1822⟩,⟨(R u49 Z2693 49),(R Z7747 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4216,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5251,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2075,Z6584,Z2075,Z2075⟩,Z3038⟩,⟨⟨(R u103 Z336 103),Z4469,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1411,Z5546,Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3385⟩,⟨⟨Z555,Z4770,Z555,Z555⟩,⟨(R u93 Z1580 93),Z5980,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z7494,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3759⟩,⟨⟨(R Z983 u84 84),Z5090,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1839,(R (R Z6321 u16 16) u80 80),Z1839,Z1839⟩,⟨Z2787,(R Z7831 u64 64),Z2787,Z2787⟩,Z4006⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4319,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1286 93),Z5419,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z6660,Z2176,Z2176⟩,(R u124 Z3093 124)⟩,⟨⟨(R u24 Z372 24),Z4525,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1468 29),Z5610,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4809 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),Z6024,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R Z7551 u64 64),Z2574,Z2574⟩,Z3813⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z5116,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1866,Z6352,Z1866,Z1866⟩,(R u103 Z2832 103),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4161,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5173,Z1105,Z1105⟩,⟨(R u103 Z2013 103),Z6426,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z276,Z4376,Z276,Z276⟩,⟨Z1348,Z5457,Z1348,Z1348⟩,⟨(R u43 Z2244 43),Z6807,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z466,Z4654,Z466,Z466⟩,⟨Z1500,Z5710,Z1500,Z1500⟩,⟨(R Z2484 u80 80),(R (R Z7434 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3635⟩,⟨⟨(R Z771 u80 80),(R Z4845 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1756 102),Z6156,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7711 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1154 24),Z5225,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2062 103),Z6538,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z2997 u126 126)⟩,⟨⟨Z300,Z4430,Z300,Z300⟩,⟨Z1382,Z5521,Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R Z6862 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318⟩,⟨⟨Z510,Z4751,Z510,Z510⟩,⟨(R u93 Z1534 93),Z5846,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3715⟩,⟨⟨Z926,(R Z4900 u56 56),Z926,Z926⟩,⟨Z1826,(R (R Z6298 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2734,Z7770,Z2734,Z2734⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4235,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1204 24),Z5263,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2116 109),(R Z6600 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z343,Z4476,Z343,Z343⟩,⟨(R u20 Z1418 20),(R Z5568 u56 56),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2359 109),Z7202,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3424⟩,⟨⟨(R u76 Z599 76),Z4774,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1590 93),Z5992,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z7500 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩,⟨⟨Z988,Z5097,Z988,Z988⟩,⟨Z1849,(R (R Z6328 u16 16) u80 80),Z1849,Z1849⟩,Z2815,Z4012⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4328,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1299 93),Z5426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,(R Z6730 u64 64),Z2185,Z2185⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4535,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),Z5637,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4815,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3820⟩,⟨⟨(R u20 Z1005 20),(R Z5123 u56 56),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1870,Z6364,Z1870,Z1870⟩,Z2868,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4170,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R Z5189 u56 56),Z1128,Z1128⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6444,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z2946⟩,⟨⟨(R u102 Z283 102),Z4384,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1356,Z5466,Z1356,Z1356⟩,⟨(R u124 Z2282 124),(R Z6838 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3260⟩,⟨⟨(R u76 Z486 76),(R Z4659 u56 56),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5733,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2493 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3644⟩,⟨⟨Z776,Z4854,Z776,Z776⟩,⟨(R u103 Z1797 103),Z6208,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2665 124),Z7730,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,Z5235,Z1164,Z1164⟩,⟨(R u103 Z2066 103),Z6546,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z323 u39 39),Z4451,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1386,(R Z5528 u56 56),Z1386,Z1386⟩,⟨(R u109 Z2323 109),(R Z6877 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3331⟩,⟨⟨Z529,Z4756,Z529,Z529⟩,⟨(R u29 Z1556 29),Z5960,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3722⟩,⟨⟨(R Z932 u84 84),Z5061,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1830,(R (R Z6309 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u102 Z2763 102),(R Z7790 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4240 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5272,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,(R u124 Z3085 124)⟩,⟨⟨Z347,Z4495,Z347,Z347⟩,⟨(R u124 Z1443 124),(R Z5583 u56 56),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2382,Z7224,Z2382,Z2382⟩,Z3454⟩,⟨⟨(R u76 Z606 76),Z4783,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1594 93),Z6002,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z7522,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3771⟩,⟨⟨(R u20 Z993 20),Z5103,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1858,(R (R Z6337 u16 16) u80 80),Z1858,Z1858⟩,(R u103 Z2819 103),Z4030⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4342,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1311,Z5432,Z1311,Z1311⟩,⟨(R u43 Z2192 43),(R (R Z6782 u16 16) u80 80),(R u43 Z2192 43),(R u43 Z2192 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4539 u56 56),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1488 93),Z5653,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7403 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R Z695 u16 16),Z4825,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6068,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z7590,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3830⟩,⟨⟨(R u20 Z1009 20),Z5131,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u102 Z1966 102),Z6378,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2874,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27290 ok27290)
