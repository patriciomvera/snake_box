import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s39458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 9003074071839315427408) (lf 57349)) (node (lf 127005875364007) (lf 1135006073083625524) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 8855355976573503766558) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 1130533258372415502) (lf 16175145191) (lf 16175145191))) (node (node (lf 145136138895364) (lf 3309923) (lf 145136138895364) (lf 145136138895364)) (node (lf 855780147877691534) (lf 1135039055815114787) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 184725470322764) (lf 109962706190380) (lf 184725470322764) (lf 184725470322764)) (node (lf 132507192058031) (lf 1098968479434702884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1946329107) (lf 13087801408) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 9372080996614564446262) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 138004682096710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345237) (lf 1135014319085289502) (lf 14832345237) (lf 14832345237)) (node (lf 12953559197) (lf 7526983236581629083676) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 1130511267736879112) (lf 942147) (lf 942147)) (node (lf 115457101795695841518534718) (lf 9076861011850404134926) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 105558753960000) (lf 128105521160329) (lf 128105521160329)) (node (lf 7181279307) (lf 109963377967158) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1130517865612050452) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 117658213859356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 7527091332868290822190) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211049) (lf 1130533259983028262) (lf 7584211049) (lf 7584211049))) (node (node (lf 2080563207) (lf 15033983072) (lf 2080563207) (lf 2080563207)) (node (lf 4362543157) (lf 139650057355316) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 9298239982621621616704) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 1130531064315183192) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075615) (lf 11275624532) (lf 15101075615) (lf 15101075615)) (node (lf 4228243487) (lf 7527055294175667142684) (lf 4228243487) (lf 4228243487)) (node (lf 1597603) (lf 1107970729612066824) (lf 1597603) (lf 1597603)) (node (lf 1974497) (lf 8560117995003019984918) (lf 1974497) (lf 1974497)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 138551888470140) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1135019267558703180) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 1130504671606538262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 900819993112264756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175145169) (lf 1130533261190987832) (lf 16175145169) (lf 16175145169))) (node (node (lf 963857191810515078) (lf 878300893853155356) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 138551351017536) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 8855401037858544992332) (lf 6376054815) (lf 6376054815)) (node (lf 16443580633) (lf 1071986464089030764) (lf 16443580633) (lf 16443580633))) (node (node (lf 1351717) (lf 810742495423397932) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 1134992876326518812) (lf 1581245) (lf 1581245)) (node (lf 15638241445) (lf 137998105100300) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 131952334995540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 6715425585324827770924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1130494776941264932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480967) (lf 1376323) (lf 10671480967) (lf 10671480967)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 7527136373262611120182) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798452) (lf 1071964473856475204) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1261056275651919880) (lf 878297595452440606) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1400987) (lf 15033172052) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 138004547862555) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727329366109) (lf 7674521149379438624776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8412526040113757855906) (lf 109964250431534) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 9371720695450234617886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 1130485979371716622) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3326247) (lf 9076861061328427384936) (lf 90119)) (node (lf 8486285992611741450374) (lf 1144013269854871604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 1144001175227105310) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1130538755930636302) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176664227982) (lf 1144052852273938499) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948557) (lf 8855355984270085161004) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 1130504672680280102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704687637) (lf 1638595) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322663) (lf 131953073193006) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 7896125303430559924288) (lf 1728715) (lf 1728715)) (node (lf 16577880279) (lf 138005219033158) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414155484147122316) (lf 94569275613228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 819747501627588636) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 936833943771676680) (lf 1990885) (lf 1990885)) (node (lf 17114833137) (lf 7674584206371291693076) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 1135012667535679552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 109964049055808) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130531059751780372) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 139648446742556) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 864786791604420654) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 1130537658029604902) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650327059) (lf 16107724912) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719529) (lf 12214501430) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369885) (lf 138551887888468) (lf 8389369885) (lf 8389369885)) (node (lf 16577896681) (lf 1130534362850115672) (lf 16577896681) (lf 16577896681))) (node (node (lf 123158188507292) (lf 123156577935456) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575599) (lf 7527091322972686172188) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 1130484879725854732) (lf 7852597349) (lf 7852597349)) (node (lf 1144052859925168320) (lf 1062931982679851030) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 963882483530252364) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 138549740404820) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873069) (lf 1130522263792844822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973625493) (lf 11678318638) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 7527136372163099492404) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896979) (lf 1130538758749208632) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551422750854) (lf 878307490923020316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 14362935382) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 9372081008709192351820) (lf 17114603743) (lf 17114603743)) (node (lf 1908921) (lf 1108015261108060268) (lf 1908921) (lf 1908921))) (node (node (lf 10773348927598900822020) (lf 109964250415148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 819747501761806366) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1130522263121756172) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 9076734923155465437220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 7449468971) (lf 138551552344148) (lf 7449468971) (lf 7449468971)) (node (lf 14966988943) (lf 8264952087519248678956) (lf 14966988943) (lf 14966988943)) (node (lf 9298240007368015970476) (lf 1130511269615927332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 13423181868) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272265) (lf 1008916279908368438) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 1107993270875504708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253979) (lf 819741998096760862) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 1130481580922486792) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675216444) (lf 7969822176946659196936) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 1144021519413788718) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7527082316872943042590) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 1130494775464869902) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 8707836088069808390212) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 100066497560630) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 783720904437121068) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 747682760227078164) (lf 15638241449) (lf 15638241449))) (node (node (lf 109962438189188) (lf 3309933) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583834159) (lf 94568469331996) (lf 7583834159) (lf 7583834159)) (node (lf 1080987069898653896) (lf 8855401020266358947884) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040911023) (lf 137999849930790) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 1335380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 105565196386356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 963875879145603136) (lf 1663131) (lf 1663131)) (node (lf 16577781975) (lf 1130531063778312272) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613777399822) (lf 98967322124340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 963862689703706652) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1044920334828765192) (lf 1990887) (lf 1990887)) (node (lf 2089153) (lf 7969930269934786052116) (lf 2089153) (lf 2089153)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 112163608428579) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 13423149140) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1130534358286712852) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 963880283097710638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 101165472202808) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 138550679928886) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 1135024767264325718) (lf 14832738461) (lf 14832738461)) (node (lf 2023641) (lf 1062977065811017832) (lf 2023641) (lf 2023641))) (node (node (lf 303139) (lf 138549740404771) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 9298023790048298139676) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 8707908120375079010326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1135019269370642508) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 1080987067146436704) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 1130533258909286422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879698046982) (lf 131954482479139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 1638568) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1144024268595511348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 936856485035114564) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393673) (lf 1008892084880957468) (lf 3825393673) (lf 3825393673)) (node (lf 2056381) (lf 17047289982) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 1135039055815114836) (lf 2089183) (lf 2089183)) (node (lf 2056315) (lf 1108016360619688046) (lf 2056315) (lf 2056315))) (node (node (lf 99517145063557) (lf 94568939421740) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 1080956280149770270) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130533258238197772) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 9076861025044543668262) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 7449468943) (lf 1135024764781297750) (lf 7449468943) (lf 7449468943)) (node (lf 130856783577290) (lf 900819992575393836) (lf 130856783577290) (lf 130856783577290)) (node (lf 69826572574827) (lf 972867689868099620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 123156845821996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 7896125297933001785398) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 118753161953307) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 1843417) (lf 1130485978969063432) (lf 1843417) (lf 1843417)) (node (lf 9335178535360133824700) (lf 7969876222341210996748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952352403462) (lf 109964250480692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 9297978755151535980574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1107999865461932102) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 1135007169977540662) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 109962841096238) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789159081) (lf 1130511268542185492) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 167133283991596) (lf 105563585773596) (lf 167133283991596) (lf 167133283991596)) (node (lf 16309215443) (lf 7527082325669036064814) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 1130522264866586662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810733704834072708) (lf 14362001475) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 8265105220901695832128) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1130534362313244752) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 105014031999119) (lf 13423149091) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 900814493943431196) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1071941932593037320) (lf 1925315) (lf 1925315)) (node (lf 2072801) (lf 9076536757075279380502) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 117661167542358) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 138551888248956) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 738675561106538518) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 112160789856286) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1080959575597416494) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194321) (lf 1130522266074546232) (lf 16175194321) (lf 16175194321))) (node (node (lf 118208171532423) (lf 878296495806578716) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 12885590080) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1144052857240010876) (lf 6510338135) (lf 6510338135)) (node (lf 16577667257) (lf 1099005862830047336) (lf 16577667257) (lf 16577667257))) (node (node (lf 1351843) (lf 139649252352126) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 8855355975473992138780) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130504670935449612) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 7674674287159932289060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 117653516222531) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132676) (lf 6641611587432091074604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1130537656955863062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 15033761888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 9371864822732938641460) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1044942876092203076) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 1144003926019784732) (lf 5972860937) (lf 5972860937)) (node (lf 2056383) (lf 131955086458956) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 9372081028500401651824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089211) (lf 6789068426640514777096) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 1135014320024813612) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 7527046288075924013086) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 9076770962947600744504) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 1080987063388209187) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783577230) (lf 7527136367765052981292) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503521126143666995246) (lf 1062939682415673380) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 98967723868206) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 1080963973643927606) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 138004279394374) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10478164998020038606868) (lf 963877533244899358) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 139654083887216) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 1130494775062216712) (lf 827459) (lf 827459)) (node (lf 14093884496544902529118) (lf 8707836057283482812428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100616656707719) (lf 98961684193332) (lf 100616656707719) (lf 100616656707719)) (node (lf 1468229558381068294) (lf 9298023791147809767454) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1621357445551800420) (lf 1130522263255973902) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227941) (lf 8707836094666878156880) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 9076861048134287851600) (lf 90117)) (node (lf 127005338427527) (lf 1135006070465912884) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 9298077834343338311710) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 1071941932995690510) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664260774) (lf 1135039060579942512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 184725470445649) (lf 963880282963492908) (lf 184725470445649) (lf 184725470445649)) (node (lf 17114734831) (lf 1130537657895387172) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190509587) (lf 1638435) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418983) (lf 11677630510) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 963880284305670208) (lf 1827019) (lf 1827019)) (node (lf 65427854778423) (lf 134150821412934) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14832345229) (lf 1144003926154002462) (lf 14832345229) (lf 14832345229)) (node (lf 16980123837) (lf 8855148809891132719132) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 74771488530440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114783983) (lf 6789077440436839301140) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 828755251310133384) (lf 963875884313002048) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5167996939) (lf 963870387090407478) (lf 5167996939) (lf 5167996939)) (node (lf 7315742795) (lf 972862741596012564) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 123155772080156) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 7896026214343152943150) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584211025) (lf 1071947981182058534) (lf 7584211025) (lf 7584211025))) (node (node (lf 3691241495) (lf 16107044899) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719541) (lf 105565330604086) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 9372026958916594040896) (lf 6241820701) (lf 6241820701)) (node (lf 135805189939383) (lf 1062968269717995608) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15101075613) (lf 13087604820) (lf 15101075613) (lf 15101075613)) (node (lf 8523341871) (lf 7527082315773431414812) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1974465) (lf 9076626829067826954262) (lf 1974465) (lf 1974465)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 139651400097918) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947140) (lf 1144026466813460556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1130511268676403222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 99517816152213) (lf 138549069316126) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 7896026217641687826484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919587536) (lf 1071957876786708536) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870386419851410) (lf 819744752848519196) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516123) (lf 139650862661696) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 9298122895628379537484) (lf 8523603999) (lf 8523603999)) (node (lf 16443580601) (lf 1130534364192292972) (lf 16443580601) (lf 16443580601))) (node (node (lf 10773132750418740527108) (lf 878300894926897196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581241) (lf 1144000075715477532) (lf 1581241) (lf 1581241)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 8707800041680603316260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 131948912214083) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 900818893063749676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 828752501791981604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222791) (lf 1597608) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508531) (lf 98967589650476) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709622509769) (lf 918844287360794678) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 1130534361507938372) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261056277933637652) (lf 810737553727979550) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056363) (lf 16107044948) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 698134917183275016) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 68727329366077) (lf 7969669054559328321544) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412490009117514285188) (lf 918841538044854318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 7527055295275178770462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 738675560569667598) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 8707800059272789360708) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286727) (lf 3195179) (lf 9076870070726705397868) (lf 286727)) (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 9298239963929923944478) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 1130485979774369812) (lf 16175145189) (lf 16175145189))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 1144052856904466556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 9298077842039919706156) (lf 15101206729) (lf 15101206729)) (node (lf 16040943791) (lf 882796796832153638) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 13691543628) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 138550143057966) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 8855355995265201438784) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 972891879123910736) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 107213927809068) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 864783497901375516) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130517864806744072) (lf 1876163) (lf 1876163)) (node (lf 17114833089) (lf 7674674278363839266836) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 1135014321366990912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 105564391243840) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1062934734143586324) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888523) (lf 3309943) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308953267) (lf 11275583518) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8855301942174068244526) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 1130538757541249062) (lf 7584161873) (lf 7584161873))) (node (node (lf 47830836371475) (lf 16912769148) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 117659958689846) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 139651399532628) (lf 15101305037) (lf 15101305037)) (node (lf 16577896665) (lf 1130537661385048152) (lf 16577896665) (lf 16577896665))) (node (node (lf 123158188507292) (lf 131952670539811) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575583) (lf 7527136358968959959068) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 698140415009931276) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 7969930271034297679894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 1008918477656555596) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 1080981569588297814) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 1044920335768289302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 12080971828) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 918844287226576948) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 107756837699611) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675913) (lf 109964250284060) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 15034024032) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 1080981565829988436) (lf 1827031) (lf 1827031)) (node (lf 1777849) (lf 1130538762238869612) (lf 1777849) (lf 1777849))) (node (node (lf 99517413531813) (lf 918828887084204067) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 109962438361118) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1044920335097200652) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 4228243495) (lf 139651063988308) (lf 4228243495) (lf 4228243495)) (node (lf 16040730767) (lf 8855247897879028072492) (lf 16040730767) (lf 16040730767)) (node (lf 9298226494919463764140) (lf 90170355925028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422724115) (lf 11678277678) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258007) (lf 112161729380396) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 1080973873946427446) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549861) (lf 1130538759554515012) (lf 16980549861) (lf 16980549861))) (node (node (lf 221203) (lf 878301993499017246) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 698139315229851656) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 9076861008551869251592) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912193109418018) (lf 819754099167117364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026932878649893058) (lf 7527091324072197799966) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 828747553117241358) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 100061195821110) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874766045380) (lf 109962706878508) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108474212521) (lf 1130494775867523092) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 7583834157) (lf 95667980976156) (lf 7583834157) (lf 7583834157)) (node (lf 1728595) (lf 9298122878036193493036) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 936839992360697894) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 688195) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 13423247412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1008911876090396736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781943) (lf 1062963871671484496) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546511) (lf 100066832859171) (lf 10671546511) (lf 10671546511)) (node (lf 4362592311) (lf 1080956280015552540) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130531058946473992) (lf 1892547) (lf 1892547)) (node (lf 17114734785) (lf 9076861015148939018260) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 112163609141324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 117661167321174) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1098963531162615828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 100066161770526) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 918829987132964910) (lf 1761367) (lf 1761367)) (node (lf 132507192107217) (lf 138001057890360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171532435) (lf 17047249022) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 139650191573046) (lf 12416622761) (lf 12416622761)) (node (lf 16980353181) (lf 1144031966519083094) (lf 16980353181) (lf 16980353181)) (node (lf 2023609) (lf 1130533264412213352) (lf 2023609) (lf 2023609))) (node (node (lf 319523) (lf 138549740724348) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 918844285615964188) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 9076843001849941131286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 1144026466477916236) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 1135039058768003184) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 1071941933532561430) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215988393071165446) (lf 10940022812) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 6936804533563976614036) (lf 13691584588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068054) (lf 7896125296833490157620) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577880243) (lf 1130517868833275972) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972877321) (lf 1080971123422527516) (lf 5972877321) (lf 5972877321)) (node (lf 1564851) (lf 13690896460) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1144046255204073556) (lf 1826975) (lf 1826975)) (node (lf 1024123) (lf 1130538762373087342) (lf 1024123) (lf 1024123))) (node (node (lf 125906229469349) (lf 94563637682220) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 1144006674933071902) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1071941932861472780) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 972878680487936056) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 1135024762163740739) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059750981774) (lf 7527091331768779194412) (lf 122059750981774) (lf 122059750981774)) (node (lf 69826572574767) (lf 1130522264732368932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 131952938975276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 8855355989767643299894) (lf 778315) (lf 778315)) (node (lf 1135041812513980596) (lf 118757658394694) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269899) (lf 89620801552414) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 138553498501216) (lf 4094074909) (lf 4094074909)) (node (lf 1843409) (lf 738675560167014408) (lf 1843409) (lf 1843409)) (node (lf 2089087) (lf 7969930265536739541004) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 918833285130780707) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 7527136360068471586846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365787996326) (lf 85221681184782) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522847) (lf 1044953867785797702) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 1144014369366499382) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045320) (lf 95668786593838) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638012073) (lf 85222083837972) (lf 15638012073) (lf 15638012073))) (node (node (lf 5033287691) (lf 3178869) (lf 5033287691) (lf 5033287691)) (node (lf 167133284139054) (lf 13423050780) (lf 167133284139054) (lf 167133284139054)) (node (lf 14430134419) (lf 810743596075876398) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1044926383417786406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966516703364) (lf 14362894422) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 8855401031261475225664) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 1130537660848177232) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 13423370408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 7527046286976412385308) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130534357481406472) (lf 1925283) (lf 1925283)) (node (lf 2072769) (lf 828744799506333718) (lf 2072769) (lf 2072769)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 123158725681248) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 139651399876734) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 1130493676490096662) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 10603888670) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 1135002771931168814) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175177961) (lf 1044936279022436408) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782210711) (lf 878297595318222876) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 117660629778496) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 963882476215369804) (lf 8523620447) (lf 8523620447)) (node (lf 2007273) (lf 1130537662458789992) (lf 2007273) (lf 2007273))) (node (node (lf 1368227) (lf 139651064332414) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 9298077833243826683932) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 7674728330355460833316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 117660831105108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117504253868195217548) (lf 900815594528817196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 1107970730551590934) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 10603749406) (lf 10671480971) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 16107503728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 963869282075836468) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415253) (lf 1130531062973005892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5973155861) (lf 1144021518205829148) (lf 5973155861) (lf 5973155861)) (node (lf 1466539) (lf 138552156323916) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 137997836312584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056435) (lf 7674512142180183867400) (lf 2056435) (lf 2056435))) (node (node (lf 125905692565637) (lf 1144021519279570988) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565911115702338) (lf 774706002963824670) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986864231) (lf 1107970729880502284) (lf 7986864231) (lf 7986864231)) (node (lf 3326223) (lf 9076861034940148318264) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 1135030262339436640) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 8855301941074556616748) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 1130533259848810532) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 100067235512366) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 1135007169977679926) (lf 1810635) (lf 1810635)) (node (lf 65428660084791) (lf 129752774836294) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10478164998020038606860) (lf 1008893184392585246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 139654889193596) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 828747552714588168) (lf 827427) (lf 827427)) (node (lf 14093884496544902529086) (lf 9076861010750892507148) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005875314855) (lf 963869287243235380) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 109961766666270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919140266084) (lf 1044920335231418382) (lf 197919140266084) (lf 197919140266084)) (node (lf 3260709) (lf 9076770976141740277840) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 9076843038133824847960) (lf 286725)) (node (lf 6715398561535624495238) (lf 1135014320561684532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906181) (lf 1080950779504394270) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1130534357884059662) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261111941) (lf 3211625) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 1144046259834699888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 1080973873275338796) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 1107975678689460260) (lf 16175194287) (lf 16175194287))) (node (node (lf 3557007381) (lf 1638563) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 117659421818926) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 1144024269400817728) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 138005084799046) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14832607389) (lf 1144001175226966046) (lf 14832607389) (lf 14832607389)) (node (lf 12685058221) (lf 9371657643955939688476) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 85221278531592) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 7674521155976508391444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468516) (lf 963875879145463872) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12175328511995280900106) (lf 1135007172930797622) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960523) (lf 1130522263658627092) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 3162487) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 131951865233436) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 9297978763947629002798) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 1130534359494672422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838725143) (lf 16107462768) (lf 5838725143) (lf 5838725143)) (node (lf 101717107974313) (lf 13423263798) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 112163608494156) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 1130533263338471512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12886196380) (lf 117660831776854) (lf 12886196380) (lf 12886196380)) (node (lf 8523341855) (lf 8855247889082935050268) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 1843393) (lf 936831191234428950) (lf 1843393) (lf 1843393)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 112155823800387) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114947084) (lf 117659019165780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 85222218055702) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 9371765743541136310324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1130534360702631992) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 819740898585133084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 13691846732) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 9371909871923351961676) (lf 15101321431) (lf 15101321431)) (node (lf 16443449529) (lf 1099008061853302892) (lf 16443449529) (lf 16443449529))) (node (node (lf 10773348927599370608674) (lf 878307491996762156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1597507) (lf 774711505488019486) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 8781587017975575740452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 138549404860500) (lf 1433647) (lf 1433647)) (node (lf 16040730827) (lf 7527082324569524437036) (lf 16040730827) (lf 16040730827)) (node (lf 9298240007368016167084) (lf 1130504672546062372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745353871) (lf 11544059948) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 100067101294636) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 109963377279030) (lf 15101272279) (lf 15101272279)) (node (lf 16980549875) (lf 1098986071620747332) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056277933637640) (lf 810734798842003486) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056347) (lf 16912449620) (lf 2056347) (lf 2056347)) (node (lf 15101321425) (lf 1130480481410842632) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675347548) (lf 7674584199774221926408) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526037914533249156) (lf 1080971124630487086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 9297942726354516951070) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1130493675953225742) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 8781587035567761784900) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 9076897092324469669996) (lf 548871)) (node (lf 8486322024707295297670) (lf 864791188510081078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 9372026940224896368670) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 738675560972320788) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812293645844612) (lf 3195245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362461229) (lf 86871887822876) (lf 4362461229) (lf 4362461229)) (node (lf 16174948553) (lf 9371864818334892130348) (lf 16174948553) (lf 16174948553)) (node (lf 17114718439) (lf 1130511269750145062) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 13690830915) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 139649654702126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 9298077853035035983936) (lf 1728667) (lf 1728667)) (node (lf 17114783959) (lf 1130522267685158992) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960965571011592206) (lf 95668786282531) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 109962438344732) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 972862740790706184) (lf 1876131) (lf 1876131)) (node (lf 2089201) (lf 7969822183543728963604) (lf 2089201) (lf 2089201)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 1144019866924638272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925323) (lf 963875884648546368) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1130533258775068692) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9298023799943902789678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 882806692436803640) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 30238650327047) (lf 16912449603) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639145) (lf 123157516910646) (lf 12416639145) (lf 12416639145)) (node (lf 15101304989) (lf 1008923977697722454) (lf 15101304989) (lf 15101304989)) (node (lf 16577896633) (lf 1108004265991782488) (lf 16577896633) (lf 16577896633))) (node (node (lf 15033958558) (lf 131952670957680) (lf 15033958558) (lf 15033958558)) (node (lf 12819292335) (lf 7896071240443822080028) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130485979237498892) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 9076734915458884042774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 1008918479804039244) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 1135024765116842070) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1130531059885998102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025301) (lf 12215189558) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568621101266) (lf 963880283500363828) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662547) (lf 107762541969476) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 918841536836894748) (lf 3825393685) (lf 3825393685)) (node (lf 1548459) (lf 16107765872) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 1135024762163740756) (lf 17114587351) (lf 17114587351)) (node (lf 15638143161) (lf 1099009161364930670) (lf 15638143161) (lf 15638143161))) (node (node (lf 95119098552453) (lf 918828892922937388) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 918826693564137502) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1130531059214909452) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 9076861023945032040484) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 1008923977362178134) (lf 3154436111) (lf 3154436111)) (node (lf 16040681615) (lf 9297969755648862617644) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 137999715713060) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5570207763) (lf 13087653934) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 11543412780) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1135017069474971702) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 114359611818054) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286299) (lf 109964250300446) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 138552827412566) (lf 4362575901) (lf 4362575901)) (node (lf 15101272273) (lf 1130484879457419272) (lf 15101272273) (lf 15101272273)) (node (lf 114852565098911132447113276) (lf 8707538819708075819020) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794593103878) (lf 864790095440904244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 918844288368394372) (lf 7896026205547059920926) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 1130504671069667342) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 972891874627551302) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 963877534855512118) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211803272) (lf 918828893258481708) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175145161) (lf 1130504671472320532) (lf 16175145161) (lf 16175145161))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 167130062766124) (lf 98966515908636) (lf 167130062766124) (lf 167130062766124)) (node (lf 5839167571) (lf 9298239971626505338924) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 1130517866820010022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966516703378) (lf 1597524) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651826838) (lf 112162266251316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1080969471202066496) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 1130533262801600592) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095703) (lf 100066833752118) (lf 12819095703) (lf 12819095703)) (node (lf 4362592303) (lf 1144006674798854172) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1062934733338279944) (lf 1892515) (lf 1892515)) (node (lf 17114603713) (lf 7674584207470803320854) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 112163609403468) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 123158725460064) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1130537656821645332) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 105563719991326) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 7896125293534955274286) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194345) (lf 936849887965347896) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 734173611149213724) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526441) (lf 13423345728) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232406172) (lf 1135039060915486832) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 16577798361) (lf 1071984265065775208) (lf 16577798361) (lf 16577798361))) (node (node (lf 352291) (lf 138551552704636) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 918820091528314908) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 9076861016248450646038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 1144026468625399884) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 1144046258022760560) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 1130534358420930582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1215997189164187654) (lf 10469531676) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424759972) (lf 1376340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621101206) (lf 8855355988668131672116) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16309182643) (lf 972885282054144068) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155863) (lf 1134996726765027356) (lf 5973155863) (lf 5973155863)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1144052852273938516) (lf 17114587295) (lf 17114587295)) (node (lf 1040507) (lf 1130538762775740532) (lf 1040507) (lf 1040507))) (node (node (lf 125905424130181) (lf 1080958479508570156) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 6420241643651337650206) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1130534357749841932) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 1107986671322316856) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 1135024766928781398) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855844003982) (lf 819749695819005996) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438324271) (lf 1044925283906158628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 138550008840236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 9298077847537477845046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 138003205521478) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 86867056287774) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 139653010145376) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1130493675550572552) (lf 843877) (lf 843877)) (node (lf 69826975227999) (lf 8560226075896518934540) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 96218610196615) (lf 918841538447507508) (lf 96218610196615) (lf 96218610196615)) (node (lf 1468229559387742274) (lf 864777995511398430) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1908841) (lf 137998239318030) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1108013059601662022) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 109964250579008) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 109963243749428) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 137998641971220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 167133284139052) (lf 112160655638556) (lf 167133284139052) (lf 167133284139052)) (node (lf 16309182611) (lf 8855247898978539700270) (lf 16309182611) (lf 16309182611)) (node (lf 7584211053) (lf 1130531060959739942) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 131953475846196) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 9298122889031309770816) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323415) (lf 1130538760359821392) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12953313437) (lf 112161460944931) (lf 12953313437) (lf 12953313437)) (node (lf 4228309023) (lf 9371720694350722990108) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1098963530357309448) (lf 1990851) (lf 1990851)) (node (lf 16980517057) (lf 7674674279463350894614) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 131954818023459) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 112161461010508) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 747682760361295894) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907527) (lf 8855401021365870575662) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507057856721) (lf 1130531062167699512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782145159) (lf 810737553593761820) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 123158187999296) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 1080976068271833164) (lf 6510338079) (lf 6510338079)) (node (lf 2007257) (lf 1108013062084804712) (lf 2007257) (lf 2007257))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 9371864809538799108124) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130511268005314572) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 936838887815823396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 123156241842260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 7527055302971760164908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1130538756467507222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 13087522846) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 16912810108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 9372026952319524274228) (lf 5973401685) (lf 5973401685)) (node (lf 68727329300565) (lf 1062957274601717828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5973155849) (lf 92369916772382) (lf 5973155849) (lf 5973155849)) (node (lf 1466523) (lf 139651667968076) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 138001863180315) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056427) (lf 7969660047360073564168) (lf 2056427) (lf 2056427))) (node (node (lf 125906229436549) (lf 878307492130979886) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868503918561476612) (lf 8855211861385427648542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927751) (lf 1130538755796418572) (lf 7449927751) (lf 7449927751)) (node (lf 3522835) (lf 936856480001867844) (lf 3522835) (lf 3522835)))) (node (node (node (lf 747680011046158471) (lf 3228003) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 131403384938639) (lf 1135030259721961539) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 9371810775139363586092) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 1071946881670430756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 105564793733166) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 9371954895824997842998) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 138004547862598) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 85837127663780156267462668) (lf 1080950779503992862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 756691609286066204) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1130504670667014152) (lf 843843) (lf 843843)) (node (lf 14093884496544902398014) (lf 6789077437138304417806) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127004935774343) (lf 1008905283517022260) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 918821191039942686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919610052710) (lf 1130531059349127182) (lf 197919610052710) (lf 197919610052710)) (node (lf 3309861) (lf 8707908152260916215888) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 9076861052532334362712) (lf 548869)) (node (lf 8486322024707362447522) (lf 1144013272338382900) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502109321) (lf 1134993975838146590) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 1098963530759962638) (lf 15638257833) (lf 15638257833))) (node (node (lf 92368171745412) (lf 3228009) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 1144052854756982908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 918828887621337132) (lf 15101206733) (lf 15101206733)) (node (lf 17114718443) (lf 1130538757407031332) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704491029) (lf 1638467) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 123156980039726) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 918839882737614912) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 135250333057094) (lf 17114783987) (lf 17114783987))) (node (node (lf 121506572181645) (lf 1144021518340046878) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 774711505353801756) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 137997836664840) (lf 1925349) (lf 1925349)) (node (lf 2089213) (lf 7969669061156398088212) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 1135012670153392192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 1144014372185554998) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1044920335634071572) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3211639) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 138548935098396) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 7527136368864564609070) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 1098969578946330662) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838921751) (lf 16107044931) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 112162400469046) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 131954818023508) (lf 6241755165) (lf 6241755165)) (node (lf 2023669) (lf 1071975468972752984) (lf 2023669) (lf 2023669))) (node (node (lf 15033680028) (lf 123156577386531) (lf 15033680028) (lf 15033680028)) (node (lf 12953575607) (lf 900819991501651996) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437)) (node (lf 16175079617) (lf 1044917583901933590) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (node (lf 4094009381) (lf 112163272949836) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323595) (lf 131952670539860) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 137998776188950) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 11544100908) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 900825490670485556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 1130537659237564472) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851398) (lf 864780749122306076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 1638484) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 9298239989218691383372) (lf 1843423) (lf 1843423)) (node (lf 1908953) (lf 1130537662727225452) (lf 1908953) (lf 1908953))) (node (node (lf 10773348923200854310916) (lf 109962706837548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 783718704742776862) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 972862741059141644) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 9002947946860493013028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 3154468903) (lf 138546787287107) (lf 3154468903) (lf 3154468903)) (node (lf 16040845521) (lf 810742496564248620) (lf 16040845521) (lf 16040845521)) (node (lf 8855504637150434525356) (lf 882795697320525860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 105564659515436) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 963880283634581558) (lf 14564384969) (lf 14564384969)) (node (lf 16443662517) (lf 1130537660042870852) (lf 16443662517) (lf 16443662517))) (node (node (lf 237595) (lf 819744752982736926) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 17046683732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 698136016694919176) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 7674674271766769500168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113556504708) (lf 1144009973803499566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 9371729702649489375262) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 747682759824424974) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 9076734940747651481668) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 109964250497078) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 9372080983420424912926) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1130493676355878932) (lf 15638241481) (lf 15638241481))) (node (node (lf 109962438189190) (lf 3244397) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583686701) (lf 11275567132) (lf 7583686701) (lf 7583686701)) (node (lf 132505178579145) (lf 1144008871808499756) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452463) (lf 91269867552806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 13691805772) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 100067638165556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 9371864829330008408128) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 1044949473161969744) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399830) (lf 95668787241006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 918826693429919772) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130522262853320712) (lf 1925351) (lf 1925351)) (node (lf 2089185) (lf 9002839851673342902292) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 112163609182284) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 1071941933398343700) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 109962840408110) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1130511270958104632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 131953610063926) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353229) (lf 1080981571735781462) (lf 16980353229) (lf 16980353229)) (node (lf 2023657) (lf 1130538760896692312) (lf 2023657) (lf 2023657))) (node (node (lf 15033958556) (lf 131954482937968) (lf 15033958556) (lf 15033958556)) (node (lf 12819292319) (lf 8855301932278463594524) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 8560262110191096102934) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1080976073842098252) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1144031964371599446) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1062934734277804054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 107214463729699) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 12886278208) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962176150) (lf 1080973873812209716) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16443662515) (lf 138001863196740) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 89620667334684) (lf 5972877333) (lf 5972877333)) (node (lf 1548443) (lf 16913072252) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 1144031961552699476) (lf 14967038111) (lf 14967038111)) (node (lf 1108019664322756792) (lf 1130537662861443182) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 125905692598437) (lf 918841537910636588) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 963862689837924382) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1062934733606715404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 8707800042780114944038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 1080981571400237142) (lf 7449468967) (lf 7449468967)) (node (lf 16040845455) (lf 9371756731943835041836) (lf 16040845455) (lf 16040845455)) (node (lf 1957999) (lf 936838892849070116) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 12080930868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 117659287601196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 1144024268729729078) (lf 761939) (lf 761939)) (node (lf 16443547829) (lf 138002668585030) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302683) (lf 918823944785068062) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 139652339056726) (lf 8389140541) (lf 8389140541)) (node (lf 15101272273) (lf 698140414741495816) (lf 15101272273) (lf 15101272273)) (node (lf 16980549869) (lf 7674584201973245181964) (lf 16980549869) (lf 16980549869))) (node (node (lf 10847144912192639614982) (lf 864790088998453300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 8855256897381701435422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 882790748645785614) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1062963868517138502) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 1135007172595253302) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476249731208) (lf 1135001675372658732) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145129) (lf 882790749048438804) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667130412) (lf 100066027552796) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 102158438002440724053245970) (lf 9372080991117006307372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 972868789379727398) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 14362001443) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 12080283700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1135012667535818816) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 1071971070926241872) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 105564391891008) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 6641602571436743295004) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130533257969762312) (lf 1990891) (lf 1990891)) (node (lf 2072817) (lf 8707601875600417259542) (lf 2072817) (lf 2072817)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 13423370324) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 131954818482288) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 1130538756333289492) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 13423067166) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9298077843139431333934) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 1130517868027969592) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985488007) (lf 107213659275292) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992488) (lf 112163071557696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826911) (lf 1144046260170244208) (lf 1826911) (lf 1826911)) (node (lf 16577798329) (lf 1130534363923857512) (lf 16577798329) (lf 16577798329))) (node (node (lf 417827) (lf 139649252048931) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 7896125283639350624284) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 828747552983023628) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 7674593222366639472676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 117658683621460) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1144052855092527228) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 1098963531296833558) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215997190170861574) (lf 13087506460) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857885867424759956) (lf 14362673238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 9298077846437966217268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 1130522266879852612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825377289) (lf 1135014318951071772) (lf 3825377289) (lf 3825377289)) (node (lf 1564827) (lf 123158993305676) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 9298239994716249522262) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 5534689829625983565832) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 1080971124496269356) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 6715389548831227346974) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 1098963530625744908) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 8707800052675719594040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 1144031966183538774) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065159822) (lf 9371765739143089799212) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438291503) (lf 1130531060825522212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 139649520484396) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 9371864823832450269238) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 127553751547974) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10478164980977407000588) (lf 107212987596830) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 138554572243056) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 747682759421771784) (lf 942181) (lf 942181)) (node (lf 69826975227967) (lf 8781587004781436207116) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 127005338443943) (lf 98966985932852) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468220762288046086) (lf 8855301933377975222302) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1621357445551800420) (lf 936833944174329870) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195173) (lf 1108015258624950342) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 105564055699520) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 918833291304992820) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 936833944576983060) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3228021) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 10469670940) (lf 3691421747) (lf 3691421747)) (node (lf 1089988771729391762) (lf 9371756733043346669614) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856913489) (lf 1062940781927301158) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (node (lf 4362543159) (lf 138550545711156) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 9371909865326282195008) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 1044953871208480856) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15100797085) (lf 112163273637964) (lf 15100797085) (lf 15100797085)) (node (lf 8523341879) (lf 7084333436405832597532) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1130537656016338952) (lf 1990819) (lf 1990819)) (node (lf 16980385985) (lf 7969822184643240591382) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 131954818703472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1080976072030158924) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 1130494776001740822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 9372080992216517935150) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177937) (lf 1062950677531951160) (lf 16175177937) (lf 16175177937))) (node (node (lf 819742003734659206) (lf 810733699330375708) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007677) (lf 131954281152576) (lf 1007677) (lf 1007677)) (node (lf 8523604055) (lf 1135019264605585484) (lf 8523604055) (lf 8523604055)) (node (lf 2007225) (lf 1130538761970434152) (lf 2007225) (lf 2007225))) (node (node (lf 1466531) (lf 878297596391964716) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 963856087936303132) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 85221546967052) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 7969930278730879074340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 123158389325908) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 7895990184446622285868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 747687708499165220) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 1376419) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 17047027838) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 900825490804703286) (lf 6510288983) (lf 6510288983)) (node (lf 68727329169461) (lf 1130533261996294212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261038683465875464) (lf 878296495940796446) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056371) (lf 14362001492) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 138004279394331) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 6789077433839769534472) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 109962840096803) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512599404548) (lf 9297933719155262193694) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 698140415144149006) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 7969930296323065118788) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 1144037459110920259) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 918844286689706028) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1130534359360454692) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 13423198254) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 9298239977124063477814) (lf 1810587) (lf 1810587)) (node (lf 69826975162423) (lf 130852286480454) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10537312397) (lf 1134996726899245086) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 7084261378811794538524) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 882790748243132424) (lf 843811) (lf 843811)) (node (lf 14093884496544365527102) (lf 7674584203072756809742) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311039013061) (lf 7896125284738862252062) (lf 119311039013061) (lf 119311039013061)) (node (lf 197919610052708) (lf 1062934733740933134) (lf 197919610052708) (lf 197919610052708)) (node (lf 3326245) (lf 8781713142954398154832) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1794885519f8e923ee28cec72f1f91466e3f187eca33308f41b350f1a1e220ca8cbc03722c946560d985e305da07ba8c7c055231d464e0d985e503dd42be2f590aea313018c8c891890101464601780371f760f3c2df918f880a0fc28c6c1931efd462e13681eca3131f348c3c823108644128c2c15d1f71460e0bf9181809a03328bfc3c90bc212d41fd517d803a044a8bdc1591f1145e609383faa2ef05447ca5175802200748b4517390d2201a8b8c5970d2945be2d385faa2db001c2fd516b8bf6452e8818007a1aa220a002c07b1f6e3ef42f280771efe000c0008005000e09b48a581ed03162024411884307f612cc25a814305fe3f228b4c17f0225459e13781eca2cb0f1c2da84a507c1458e3e691619046210c88144d582ba3efa1fbc3c907ed134e269850109a9457e36585c90b45457625383e0a2b7172445a5021879e40828acc04d02fe44528a2c2ed2289455e01a80311edd45562f084bf07f5454e43487ca862b01cc046431386260d4c18a5151808a448a862c1b1218945160d99144a29f051400a8088a29b06cc17381ef21d217f28a5c1b304da07b40689149900a1f6645487d8a28f0054008813ea28b176403581eea287088416ec411011d0b6616e834b05b145060b487550a760e943be9017031d44fe2a584cca27b153c268414786de0da41b58c6c8287051c00e81428cdb109c239466981e204422c3c66d0b0e19a289dc47908e2029407351398bae17ea89bc5cd03cd44d604e80c2a2670eb418651318b3e00b2897c0f1028144b62c285870d2944ae411888aa2531714828424f915e20ec88141c7836200ec12781c6a24f03c408b5125813a039a891c09d018d44860dd820d8be2083288fc3a920d944764658821868e20bc410511b8936153c26648ad85e2231c40dc8ad103544661e785cd07e5445e12d8263046e031288ac09d0189444e0b9816d0189444641e88b1113943268648694a21f06f411b802ca21b1e0c34a510b80c6439a884c2e703dd441e00f85a2a20b1794881c3c907f144061e4806f07f5228644988a0a1ff0a8c1b350fd869e0d8412c50fb80aa044a87cc1bb0bde168a87bc82d0f8943d610a85ef00ea0822879c07121811fde04087f721e322c43e350ef910e20464548810a1db17e4875c1ed21d320b4441480d915e2032427d0d5109d439e1e483f921cb020441d88af0f89438e11a8280a1c33b1c15b8e34a1bf12b445c8857915a215a86ec69301ce11ca45ac3cf080e012c1f847b9916a1ee4436855ca1b70db41de50d98a361d921efc3c707bd435e1e483f4a1ab22bc41d50d389fe144422d50d185ce3082867c1b1038d1d9e3a98766a19b01cc04447658ea61d92863c75b218d432e1e385ab07bd432611a8366a18f1b3428950c5856e16b401f81c8a18716ac2fd50c1846a028c07340cd81e2044a064c0c90026033285fc169073a048c0c750bd86f2190c3b550bb90e621d441547b1898a1eec3f7411b82ce15742548178822b045400a811a812306e402485cb0596086c0f2408f8122004404747af80aa0fb2224c00f0f621eba050c0a10892031a85cc55f0efe42de460886a8fbf22b43ef50b5876a1e12859c5bf07d542c62e082130c3942be0dd82fb042e082a856c6a12157174c2fe50a98b5a071a853c0a304e6039a843c1ad0a5a0692006c00d0002421a852c2ab06cd428e151830ea13f064c84f80e6a143015408b509f8046050284ec7a30359426e4578882a10b05b4842509981e205123c2c7590f09424e1e79092a12f0f3c0dc8057005942562c9858521270fcc24283f0914708d412c47b58f6a228a701ce051c06144a848c5cd00ae0fba847c869106d42360c9813f0046039a845c8b10fed422607983668fff03c402982d1022d1ede3db87fe814f05cc05350878b5617ec82a83e0a10b144c1a88188a10714ac213848708b5420616285cb0d9e1bca838c1cd00591fae83887eaa0ff19bc14347c38fd61f0c435855ea0fb171c333507b8eb208342f785f10f0941e62f8820aa0ef06ec106507581e204fa839c0e5050d41c6461886aa0df0394836c235050d41ae42e855ea0d320d43e9c8a90fa5223e454888ea0cf22c44195065911e22a441a506390d621664618858a0c31f8c436485da03a21b242dc87510b91eee3dd885aa0bf20dc43487fca0bb14bc230505b86fe410a82cc61b0839205e40b88ad0fc9415e00680010b560f7c2fd9055906622c4442505385222bfa828c6270cc9413e40b88ad1171413611a8282a0971efc45e4897815218d482147bd8f7a225a818c3772061412646088b2a08f0d6c1455045837a06fc1b35043846a097a820d029169940fe3ab838d0cc21dc2811c753204540f681383bca077209c3f1c8b70fc540e60e59037870a096281ac3d107a6144a482c909120a00b2819c495098940c6294863d0ed540be151902d846a0e141b3502b82ce14a40bc502985262ba2813d01d104d40962498512a04714a43b450218b920fc243cc7f5105b22bc40047c18f8220b23d6c7ad10f2160a80fc0f10059407645b88b4a037209480cc8c30fd5405e46487f190ea1fc2460c8c3118140561c2825aa027160c44188af10f11f9e46088c310491efe3df87e68ac7059c28e836d02f115860b4853d072e063a276c56309da1582808c63306c2144a807c42d08e1) (ReplayFast.packedGroup 6 0x1b47de4f898d3217da7b7c09501a92276020915c9077189c33147cb8096104a1fdc5d72442426c89c4039800a3ef41fd8fbf0f963e240ad8fb9007222bc44191f30e7e3f1a01cc039000a20ec7ca8fbd0366175c1e4918c8f97222c01c800510763e540398fbd0bae43ac7e2804701e2488445788830bf617f48b790c323e6169434b8fc31f763f1c3b78627079e199408b917b0f9520ee0028fbd07f63efc01c8155100246ec7dc85a91f921cb47e348338b8a46e2400c1b30bae0f2489c8883115e200441d917903dd1f561d6902e8073222c7db807500723e2402387d5042a021a3eacf891f720fec7df8155243e3e523e5c385221e09621fdc7cb000a486c7de43e18562045a01cc88b1f6e01d400283e1042a0fec41e88b110661d2c7df91d51ede00e48ae8fbb0096021a1fdc88b24463f2410a8075000a3ef42eb83c907f645542598f9505f6484a1f0c88b00ea3ef40028fb9029a056c7ca8fbf0f962274106830b099209941f0814322723eec0c581931106101c7bf88af23a21f548c88f6e913b3f247dc815b1f7e00147de85d70792222c39e85711f8e0aec8f986c7110a220c45888af113a20ec8f483fb1f7612cc20384eaa44701d410a91a69013208c404522183660f24400883b03de468c1fd521f9f7e3ef4078921f108221a444480050bae430c89c91f322de42b47dd85a51f8e3f0c7e283cf0c4e428437390f8a43f222c03a80050bae0f241fd917f09663f241858144a43b011c866521b8bae45aa3e5c88b000a16942d587caa1d706cc856826f21d54866213845ea42f01c404450ed836609bc35090eca1d343a42fc52158096101c18a500f8c4e403a8b0c5d722c14636400883b03de07b41fd82df04da12cc8c652139116051400a8086a4230104861905522b9483e2f1920da1d217ea83cc1bb061641e2905d14b0bf1482600385f887c3010400285ab0bae0f242fd8885116220cc1f084ab0e563f1a903c50909ad339e17484bf19cd48162a99203884e11c28d3c1bb234d46368c68142a40321b442ac8b710a945761e385ab22b947d61e491f4a3ff10b433151fda18e144c07c849ea3f712ac8fcc3c707c1473e0d981eea39706cc2ec91cea2f701448bd43f987920b7c1fc9192a33f175c8b143f99012208c42183f8841b01ec0dd830b041945ee1e780050bae44e48b785a523963f0a7b2c5d72205222e7b2888b22f612cc7de80050792175c03183fb108220ec43488af11121f148f9919f1f8d47de0bf8110a30b0374016517b800a3d9444584d90bea106c8c2917b044e30cc26e8c30a2f745ec0a98f9500f60bec84c51f5896e0fea8c2cf65230a222a8b3c1b322cd47c62ec918aa2af16ac2e986a10bf1222e7df8f65000a3ef444587451f8e47c48f9488b9eca3ee40ab8fbf1eca3ef47dc81511f2a018c0028f892306455c04087cd1046222c8f9873d1f8d47ce2d49138a3e3018c00291ef8bae452a8d3c5f1234d47b682a9138a2571f3489585f8a3d744ac3e650b58d2642d285cc53b217122361dc81a488f322c4446447588ea140c23c51e98b6a12ac37151e3915e1f528d5c24d0b6211048e15191812a03428bbc80d05312256023808c8cf319e440488231129024e04980d49f83064c0a048ab8096022241bc55120692076461881d068d135630885a2800b22ac02d8fc11f7a1354002807300ea3e547db85e50e9a1cdc3a18fbf1f923f1c25b917f0d8e0bb441b47cb916a3eea002cfc111563ef48bb8fb70bca3d9426a87cb00ee3dfc02d918b100222bc3e28081232200147df518b8366462a3e5cf651f2a054c7df919122ee3ef47db805b010217941e487cd0f96208c4348843100e0fec0939192a2ef3d9403d8f9522ee46aa8c4d1d9236945de3a684d59f7a016c7dc84d500e601d47ca91e31f6e3e5439a91bb1f9113567dc8fbd1eca13548bb807b23123eda8f3c5bb0c4e1abc33351e585ca464a8efc0470111467638a8312915722ac7b28fc10e923ee48ce861b23bd46767de8fb923ca479c7db8fb923ca3efc8ce91c780de471a8f3cfbf04320234023815b1f1147961e487350e823f247e386c723ca023410c8fb7230f01bc8c385e2a3cb00bc02580471f763e242da82bb09560f843da86e2a3c705547df51e18e2a134a1f8c3cf07e1477e2088fbf02b63e248eec047010d476e88191d981aa1f6441f51d78a12140c26651ad906622c403791aca3ab0114043480d901a20028e9c5e500de45828e8c0450111473e17281eea39b142426651cb88ae0fca8dcc3cf00a246e22bbc5790aee15d425f915505d220de42088370e09472619781a4a38f45fc8b985e2a38b109c23b45e38366178a8e1c6210c8947061668114a37f05fc06251bd82fe06928ddc3c905da45548c99173a2e621028dcc45707dd46de0c98142a30f461c4045177a2ee3ee28dac5dd220546ce0bf804d018945868b08808a363018c881430980c645fa181c30306120d9a8d7c5752215467e040815d02a6056401791571f723e547c4817f059a19a2455d19f1f8121ee458887b0b0520de43488aa841706ec10547b58f6a20da452c705113622bc452519f8e8e3efc0ae919ea35b20f488251ab82a63efa8c7c5bf231d44260d980610bc7178c88451a98c4e199a8d3c2fd041546961e3803707c1468e25982df0289463e1e7918ea343)) (q (ReplayFast.packedGroup 6 0x11403880871f6a401c94a8fcd25363f4410c90090b5a3fdc03684b70bae0ff494ec00722714a6e7fb806b252a3f342f2927b244a088444190090b5a22c42fc900b0d564a662359002a52f01c48e85295843649ea949c04901114a462dc90cf20be47e2946cff7200e3ed494684b709a62b5a946d0071f6a4a347e881551fb6086c1108fcd201200ec12488530fea48947fb528f8d56400a946c21524f54a2e2f585c1041608240f287d503c54a262e681e4a50f2d240928ab6a50b08847ed5283851a2c1288ed11d0ef54a06206808ea4ff17340f151cb9156472c0398fb4a4fb422c0e4527b82aa3f6a93cd1ad23f149de0248086a4eb010c2d685f9110a419c84583df219e10cc1209150a4e748447c9522d80860f840e444638bb248b222ec45d09f6118a938c5e500de09bc83d526f8cb21b0a936c5ab23da42ca935d15f084e13dc23851b98bae440c41f90d51092220c8dc526984fa499e2f79076a0f309f483c5137a26e42ca932c3af0621498e392849d0da603f2930c06d23e945ee21e90b3106a21243558480812701a41fb891b107e42a43ec809322f5497e2ae881310d949762e2925b88ae0fca8ecc069205e09c48ec52598be2082292bc23d0b45213e4279102a4ab141c2888472a4a7175c928c5ab22d5493e2a9819aa49b42cc21e85fea49741542fb52498d56489c876411f823e1122923c557035941a62d88095007a0934059906907bd49162ab81a8a48710ec86545ff8bfe1202920c42708b107c61d8836681af035c09181f0a47f155c0d3523d80e6021a91dc4df246548e63f18562a46f169c35285f6a46b17141f9523389c22d7a918c175035d48be03591caa45b16ac35585f9110620b4882522b8d56489c2fe522982fe0452904d1030d3e4822913c883244b43547e152218c4e219a427c84f0901487e2d485faa16700f4859521b8d5617f2909c5b523f145ce8e7917307f946e624085f9086646e23ebc7d701a9483e2d588b0a3fb154c1d7819aa3e3086404751e58d0a11d2846c26d211946ee112808ea37316941f751b585ca42f28d5cb25025e2d228c9c2a501f9464610c918d80ea022a8bdc1bb0bde082c0169179855203f28b6c57507bd457e213845a8bff212441a45fd8bfe15d42fe515d910617da8aac5c52431453e2aa819a885710ac053514d9cd639b42894f9985ca0b9c7cc5149887a0f7a89bd05521d9446687685ab0082221483391f8a20b019c8f850f58bb207b2876c5ab0bf1120e2eb86ab2206213c24150bd9f8645cc81150b584da02542f2908ca16710f486550b180d2427a83dd07b1f853f2e35586a91f9542be30887350e821b5c2d150a98a02142423950a78b7e0fc284fcfc30bca426e136907aa1230b7c392508d81aa45240f6507b908620240f650798bde0822818c4f7206140fe2a3866ca06313ec239411b8a3a046a808d03523f9230e03b914e916f17648a648b18bb243b2457c5d921d522a62ec920e8aef01b42bb489980ae4462449c0772119220603b909e90ff06ec83d487d8eba40421fac3cf07e921d602e91f090e71a748d5486980c2462a433c3cf22bd219603791ba90c70f248aa486180de4792429c1b1215121463a990bc82f3059c0bc419182d206423b6c7530ed907160d881c4838706c40e141c9836207220bdc16702f505f60b3817c82ef059c0bb43db878e0f6a1eec3c707b90f8e1e383e2831f05a40c7418d82d206320f8c1b303e107b60d981ec83d706cc0f5477b8eaa1dea3c0c7550f011df63aa877c8ef31d543bc482f8ea640c23b4c7530ed10ff61e483fc8ed71d4c3b5477f8eaa1dfa077c82f01dd1fce41787f28fd320bc3f4484d90ea21ca411c87510991f6e41187da8f9b208c3e6449790d2125a3d9c8690f6521064348840909722644254813916e204a1a3c8b7068d205646188149033230c40c47ab91261eaa424c8a910a11f7645887dc846722c411947d191621f42007c8af001d160e4408582908f21fc2c1484590fa160a27ac86709e9207e43284f4902b218427a481390c613d224bc853092d109642484249017211c21247dd908a10921a3c81f068d0a8640a82a08f57204c1504233901608ca077c7dd01dd003e3d5800e8f671ecc007502f80d246d2811c06f23253f1e0dc91369f8b06ec87a41c78b66071a7e1c06f22091ebe1e787ae9f7f0f3c8594fbd8bd642c27ddc079214d03f60b880fc8daf1d6c36b423f837a08fa104c1bb0411081e0dd8206831305b40c441e78372079a0f2c1b903c907860dc81e083c706e40f14205837608121f6c3cf07d90fce1e783f28c671d7431942af837e0aba24fc3d3093d077e0dc81de833705bc0cd47718eae1dc27dbc37b20450fbe1e783ee87d70f3c1f54f9580f641e27bfc551216939be03d90ae91170f3c84844558a5e40fa1fac44f07dd00e61ad8355061d00167de83c9000a175c44584b307ea210443488890a9600e40378fb7037601a47bf8e6f1f9217f48b790ad0b4a16a42d586971f863f147e38fbb0ede17bc2368627079e198c2d18455218d222e7de803900d23dfc4458f9500e640bc0c98fbf010d40be7de803900de3edc0348f7f11163e540398193213e07cc0a14fc98bae0f248b683f49f7f00540a042638d8e1b8a0f7c5d9036648340f7425d84ba0d341314fb98d0a1b0a7cac0391f2a) (q (ReplayFast.packedGroup 6 0x3f32974c5ad25294b9e04092e5a2a622242fe52e38bae00d4970c5ad259d4b7e317823ea5bb05447ed52db82a23ed296cc5ad0ba61a841f09294a5a700c402e8080a58f055c7ed51bf81e20b2408b517b8b9a4b4a855c06122cd402e96391bf22a62224805917b215640228dfc0651ed646fc96bc0631fed46fe0328f6b237e3dec96ac03101014b462e692d0a5a70ffc968c05707e14b3e8958080a59b41541ef52cb88660f7a94cc0651ed6052c94c52c9841e3f6a8dfd1bf1fed482e1648110a37f01947b58063201645ec80485d3237e01447f585ab24164b1e8bd90090d42402a8dfc0651ed6402c8bd90090ba646fc885847500ca3dac01a80371f9a3fac2e6844f07e546fe04e80651ed6018c805917b2012174c963803700663fac7c991bf0866113c801869f109d4b1e0328f6b201645ec80485d3221548262e99208a58315bc275528b8b7e10041fa517ba0163fdc8bd92711fa145ee9608feb20163fdc2ee80651ed645ec7a58f4900f24a2c7e692c5806a442a945c05725154b0e02a902087eb01441fa52c1a0163fdc2ee92bf80ca3dac95ec03722154a2e109928aa2cf177c8b352b582fe44d28bdd00b1f024ad48bd8fdb257601947b5805d0f8a020295dc0651ed600bc01a80331f9a3e4c95cc21d0b824ade16481e4a2f701947b592b7006e00cc7f58f93231e45ea95bc0651ed6402c02e92b30f8a4ad686a902f1fed4abe15c92aea56701940408f6aa56316e41ef52af8b6e07228a4c5b922914ab62ee92ab8062442a954c2a3062149e62da84ab24f14a9e2539290a54748943e2529d82ae3e4a94cc1931f69485613280e6a41b020487b81eca3f701ac7da51cb9082440a8bdc15d200d450e0a58fb4a16b47ec80648c380f64a2a44ac0651ed605440a58fdb05923e4a035c14b1f2501967fb806b008a019444a8fdb1186175c2f290091fa21044110918c9187019444a8fdb1186450c80448c3a396230c03a8fd100e23e049069104918701ac022808923960194206840720063fac952929d2546220a035d0b5112a3f6c10a8fd111863ed403582212012176410d8fcd1ef600ec12488530fea20b48c58f8103da09bc805908b110a472c9529298a16b019485a9281200542d67bd8065216a45ec046840708223fdc7f5926d201145ee7bd804b00923fac7e6825d04924a9a85ac05b00ea01c47fb8fd1216a3e02461cf7b00ca230c90a8feb25521034208900322f64022954cf7b1186023a953c47d087a117460a48c3912a3f6c10d8221042a3f348048fd10b5a176494a87f5211620b444291051f02230c80192a58d5617e2461c065081a230c7fb524ba4960f7a951d2251fa14a7635591371ef60114876888321aa01d494e9102a52b00ec12490ce912b225494a9008a54348a47bd48c380de01cc044802f009201147e68f7b0492433c3fa882d21aa408c16f88c309660ff2928c06b05ca473a44ac8951fed472e03285ab0b523fac8ad900c912b01949288feb22b640342d48407112a3f4403785d90bf6220c41691caa4a322547e8806f0bb2494244ac06500ea4a548048895081a101c7fb90031fd6175c355926d1ef60114929929d80d23e0493a808704223f32942c06d24a5225644a82111f9a4a1415b8f93253701d48ef5285a52a402494d8075011122569428075112a3e4c94e82bb056e40347e68049253f172c0f2529d80ea4a54804808d2537012c0248feb25363f3294ac74700c94a160329295250a1d04804528580ca4a548ad8feb056201d494d92851f994a6e2d5927d1fed4a5615880750632403494a8fcd05b216dc8ee82192012477c03284071fee3fac93ed139008649f4442529580ea4a160248211010d49ee15183ad062149ce14c90ef0bf948ae27b84d0a3470e1482143fb8b82078a1f0d08b110a17e206bc0430b724a3415b88390f6e0722032d00701ae3f34915900700ca3fdc06b83e120123f3403991a30b720fea8d1c3e120123f34039927b24e6468c7f580f100863e4c94688390f6e072415b9285010d49ee1f090091f9a0ac493d528d894e47e293dc073010e022410c84091fa23fac02181c9244a1fd28d1c07324f6200c41e808704323f4403785e52046468c1fe527b80e6419c93d83fb87f63faa93dc04323f2129c08b8f92a4e701cc1fdc40901110f867e685d70b5a48ac1fd8fdb0bf62214441908b21aa43147c980f107c207240009102a45700bc0258047008a3fac7c98f7b094e092494843fb8b5a01cc91e8089042a0fec7e8509b8d563f1691385f887f701bc2eb80731f8a0fec7f580f124e5035e7fb8065200e035c8048049247a426c1088fd0a1370124039806f21363e4c078808907f63f142d58feaa13701242eb807324223fac0448fc5880648ac80140d78092019410f923c8127012491e40659fee3ed494a8f8100ca4a347bd8045200e12dc269809301ae3f4403a91910116402410885d71f9a0ff42d6929c81af01942f2909b23e9024e7da84b71f02019404990090bae0ff4421880901ae462c7e840d79f6a12dc7c08065012640242eb83fd1082222406b90030806430c7f540d7812640247da84b708fa1aac5b586c30d0a3f1493d40939f6a12dc7c08065081e0fdc41f884308ea1f6440485e701ae3f4410c807508ea08248ee82650125035e032826d0bca035a94ad28d1ef6) (ReplayFast.packedGroup 6 0x4c0e2e581e6a603152c23d42898d260a16144835505093fde3868f7e90a314647fb8850a5ff195422c52fd83e60c4a97dc6f5061d4be60f992f780720a0a97ac49b01f94bce03c8204a5734ae445c52f18ce64bbe1d285430efd4bb621780a6a58b171c0f1501f81fe407a0bec37702fa1b7c3f488bf258945c62c89170a5bb14943b552d785f601ec83a52c9819e41fa963c5cb0b8e1dc2962c6430a4a1db295fc52510a14aee36f88baa573215c25852b383fe44ca324c6530c92168a950c3990ef94a661ba86df0ed1131642584c4a4f319cc3bf521385460b5a8e9c5c507e1208e0fc830c8887208c22148bb86ea22ec3b451ad8bde081a873c8c10efd413e12c85c703c940860e582d4a03f1b6416b500d80f200b2805c63b0ec93fde45e884d0ab13fae1d2877d1fb7405c0c84fd1815218d412f4fcd820a05e245dd04f057d216e16d851f86b6096a1b8c7010ef905f61b8851f015e042c0be484b90b62322411c8231179111645d884b08893ed612c8f938472198a7bdc11d0dea0c427b5c1f305013d2e2e081e09e9316e494a42f98b8209ee02481e2830f010c957905f22c901ae03b901e80cb439c17c80651ed601ac0178035006e3f347f585c107e101ae03580651ed63ed4040406ba01609ec8738ff700ca3dac236846f1f6a0be40358f4b1e921f1c3e29067211643547e191031fa215d40dd80790426085c7e68fdb252a00d495790cf03923dec8068241056e02747c9804d20423fac1ef84330196061c81a851301ea00b28b9c0f1212d450e2f281eca1cf0be430d806aa0131fdc94a4fb580ca4b5c7b542f980ca3dac96b8ff72012175c0328f6b1f6a00bc01b8feb00663e4c0188f7b220640242eb884111120be47e685cd2012487c95d4fb5a012175c8b192b290034b7c1b343f980f249a217cc0651ed640247fb85d725890b1e01a87f725d10b062ec85ad254901ae0358ff684ff1794962406b80d63f34805827b20f23f442f280651ed600d403090e683331adc30e406b9fee4afc805827b20f23f440328f6b1e963d241fc90090b8220047c9803322e609fc0358fb522860b0416582c7201a46b40f191d3109e3fac1e7910f06ce066417c813ea3a701947b585e500c209ec418882d21aa408c1fe82df09664a640a451ad80ca3dac019805724f23faa8a1d17300ca3dac4008f9300660fe480485c1201609ec83c8fd103ca015c7f5874324f24032035c0651ed62004035427fa2e601947b588011f260fe480485c12016179c13d92bf03723d2c7a4801503ca0b0416582c7228600ac01180f90dae168c317836704fe0664073517380ca3dac40092c71f2522560c98148909f12ac909480187f2402480592bf04f641e47e8805325724b2407885e500ca3dac030827b03263f0483a84b305be45ca1fcd00b04f641e47e885e500ca3dac03083f9112a3ed4400902303da0b7c13288929003402c13d907923a63f421fcc27b10023ed49508f9325323ed4805827b20f23f442f280651ed6018442781e507f2451a427c0651ed600cc8d6884ea5434afc0dc827b00a603c495081e503be162c016910f013a097a400c0651ed6402c13d90791fa201840a58f9300a6200295fc0651ed6402c13d90791fa2018400880771fee3ed495f9009112a20060f285a510014b6e2e683ff07e94b26805827b20f23f447da91b51fb54afe13d80771f6a00442e0889503c941e603c90789f031764861427b84f63f447c090b11fed4aee80682d103ce0fcc0608114a45b1f1c040500780664a320e1c2b70385230e916880684f701947b5827b2012230c7ed8e6f1f6a01ac13d900911863f6c94e90071f994a7602992b8a00f09ec80488c31fb64aec0328f6b1f0201743fb9006a45b454c040500784f640244618fdb0e8640342db92bb252a07247bd82b12451230e0328f6b25b601947b588c31f9a00d413d90091f02017495987c7211605740ab90071f26463c7f591830b724a547bd51fb8b7248b2461c0651ed609ec8048f4b1e92084c8fd88c300a64a728fdc06525b63daa85ac21303c91b3e36782ae909f16942e685cb216a3faa13dc84f00ca3dac80585ef04f63e4c8fd9003258d47ee0328f6b04f647ea801c07b05f6082a13dc84f00ca3dac7c0900b0bde01747a58f49200601ec0788209041609ec13a830106ce4a847e680350b5a4afc04087c7211648b40e48feb05624282950c053059e077c1c58668a007213c0328f6b1f0201747da900325924a840178035006e3f349448feaa54301947b58f8100ba3ed480192c901021f1c84592dd1f9a4ba495052dd80ca3dac7c0805d109e3ed480192c9201617bc02981df022a045c1c5801d041205fc82152c9a01a16a415892ed0f8e422c96e81c925914b7603292dd1ed54bb60328f6b01024b7601a92c9912a3f32801cfb500ca3dac80182cd25b9400e7c0884f251e3f3495f9003022d4afe0328f6b009a3dec97487fd22a64b4a947c0530b960b440f25003909e402c2f7801d01e60824105827b0e7e0c42427cff700ca3dac7c09003200e4afc7f592c9006a00c47e68f7b1132113c947884ea593175c032910b1ed54afe2eb92bea00701947b585d71f0201748b192c8909f01947b5805d25c63f3402b85cd0bae226421983f107fe213c80152eb8b920fca964c0651ed6020401a815d2592)))) (q (q (ReplayFast.packedGroup 6 0x375c99787411b954cd61328dd31dc209342208c1504263cd4353927298bb05cc0b8909718b942ae09f82fb1e2f386c0ab8eb098bb018c6df8eff0d3a093414c880f08f221cc7664c59a66236bc73e869d0532203c23c8873101b399c02a8e0d02e205bc0ab814b1cc638e4306c2fb027d177e2ef8c5d0c1a35cc1a7836104be26f4406869d266205cc0b789c10f9220449968f16982314f498749c1805e144428384ff0a1a0204031914c90fb47ac040460d8c1a0d3c1b0825f137a177c40693310d3a071c3fc8811053a1444283847107721b160b6816f0ae606aa306cc5d069e0d8412f89bd0bbe203499884ff0a0e1444286887d005e36bc6b185b3219e1fd44168c110c1a42ac6d9460d8c421a746d785b3005e433c84588850fea06c400b8019069e0d7499a8dcb0bd6085c83b8db7138236ec1e38c590f5a1b142d185bd0c1a375c16a82b918d531662ee8dbe938336dc6d781b1002e00641a7835d00aa16fc6d382d30b460adc36289c118b21eb42ed86771bb61c6463753358ba617e2608c34f06c2097c0b9816f268e304262ec34f06c2097c4de85df101a4cc462e8daf0b661a74017816d02de433c3fc881123963694138888d052d317627f8511137a012c230834f06c2097c2ef880d0d3a4cc40b9816f18ba071c3fc888f102221cc99680e71bdd4cb6138829898bb012c0b9816f1cce110462e82711e2f039c6f1480da66239f456385b31ba6144427f81c70ffa423c406804b00aa3664717932d08be3c5c999c43f15d54cb60b8816d02de055c0ac814b1d863c9c729856f027e0ca40d4480d9ba600bc770867988820f7a2efc9bd069e0d8412f851102e205b427f8173212e014c23085df1dc2374c7178441049a2e6c60a81d1020a31922efc9bd00920d3c1b0825f0c421a742ef880d1ac619e46d982090ba217ac9968dca93c71104575480d849a2b1a2efc69d00a601240b98171212e00bc4f1824d266635fc70b93351d1609bc2ef8061053220340f6533582e605c484b820f02ae3ab2999c4410b622246439889113cb423c1ef49e38d3a18840248d630cf236cc1098dcb0ba64cb233cc26f0bbe018433c81ec937b0d3c1b0825f02e20d5c0b989bd269606e40e09097268a00b49a689e3049a4cd46e98db326660a0c34e826f1b96279430c89e093c713fc288846106c205b41ab8dcf1e823b7477d934f05063a7c13789e3015e24ea9a7c5dd007a08441098d951e62018c04086a123d643b29a6c34f06c2097c9a5817302e206e4474802ca69726f41a7836104be05c41ab817326960a0c0dd802d266223a29a5d1cb26931444283847aa68f09c40738da4a6634d1c9988dcea68f09241268e78a66f4cdc138826d1d454cde288850709fe14346f3826f1c05472e0b9816f01cd26f61a7836104be14440b8835709fe05cc99b91cb268e0a049a4909708c226f46d98da5216236fa4dec24d269a26f29a4c357069e0d8412f9337268e0a048e5851102e213fc0b9934b049a4d244de802d079e11849a6d34108823a2c1368deea69736cc6d28daf04da092c4de5349869e0d8412f91cb049a23929a2c17102e64d129a3d1cb069e0d8412f93370a2213fc235845f08d605c40b99347049a4d0499c843f212e3a4c77680050bca01bc0e3824f0fe94d1e235817102e605bc6e186a9269236bc125934126720f3c016934713a94d26235817102e605bc0dc9097005a4ce452793478d0a039a9a2c1e30372162c0165343872e0ef29a0c17102e627344e7802ca6734ce421f843b1b754ce66e184411da1472e1a7836104be05c40b991cb005a373c0dc8e79242b0924472518b9df61794037918aa3970d3c1b0825f266e3a7c6e7851109fe0f3c2308edd1df600f42f2806f239639e412485b9139e433c21e87f51e2620b48c5d18b08d637fa8e5ce9f1df617941e78edd007a162c0f191cb1e62087c8858d94a3973a7c77d806f0bca472c03785e502e605bc403910503da48546ff533782e205cc0dd802d079e162c99b8dcf1dba3bec01e93391cf2078c10882131b2a3cc499fc5d722154ce612488e8a66f13fc28883cf08c24cd412585b3139e4cdc6dd8dbf00864ce46e586a70bae4cf61f08852a67313fc28883cf08c2092c4e793371b7610ec6e1834f26714cee0ae8dc6a66f092c1e7834f09fe110421f8ed1266e3b6499cc6b713ae18ec4ec873b0ee14cde12586a70d72275a99ac58b266a0934474533582e205b46d781e3041e08446db8d6302ae044c6d353339ba6373c2d38db31b7e26fe03788b0937b05c40b989bf137a00b2998c24b1b5d4cbe0b981710ba606ec996802d0b1636fc0f182112362358a996c17302e2425c6dd804900a6358c6d391190956375c2e581571b6e083c0f0532b824a06320f0c2cb03c14ca6057817aa64f191c32885a2a64b0f4c26753238a3640f43b551e5891a03948f2481b87260bbc1de881b10514c863ae862d0a254c7e0de81bb05014c7628e8fcca63704cc09c802ca63314ec3aa81670a3a204a981c2d126054c5e11d82868de31ba437885a29a3f14e429d8d1ea62b109c22c93138b924b0c1f89311817a0622281c5090a061342987c191261b1fac2ae530b918240641d292ef032219bc067847aa613152c903847aa2831bd408e9140a38b12248e25307884e11828d4c6b323514c1624a84dd0961) (ReplayFast.packedGroup 6 0x17143fc817302e2425c2e2860d22a622242fe90ad0d5639f400291c1889a46a2306c03102e205bc040815d02a601847318e390c1a397a3fcc03104924ba416392d90ff2422c00480630fa6221405985fd08661a5c33386271dfd0bf603183fc859b0b343e3915320ce22249a590c2859b4d449a785ab059a419c442915721864ccc89c85d91d6236fc77f8f071d1e4b4c17e83f91be50b3601b889d22ca0b340408e5780c63ac2166c081059a01840b68ea723823842166c16d02de02040a980631c364b5c08a82cd1cad4d4e0b8816d00a6044a9a8d34f1ac635ec9a885d50bb236846bb91a7041e35cc97487fd211e4d2a9a8c03d0b5605c40b685fb242222146b59067211645947a48d9d1ae60b340298118a69f16ac0b8816d269e17ec908888520ce422c0ae8d631ad600f47a491651ae6367402982d102314d3e2eb815d1b094d2e2eb85d526954d3631390f8a6734ce4783534b9b0a3c1c8cb93398e4e3c0a99ac5c5259d4cce2ea85faa65f05c40b68112a26305c40b9859d22614b3e22683eea25715c41e181a89e8b0b9c50749bd8916069a406c4850c3904060b68114815b26f4017834f06c2097c28884ff015a373c08084611dba20346ca8049008e4cc473c8e2b15d23d14789840d254e3c8a7a2c43d15d531668038f2290e7401c789480d815a0d3c1b0825f137a040476e802f1b9e21cc73c8053101a3cc462c910b1df531662eb8efa901b3b744398e790b8238ac40687c70f8a419c86a884f1e8a3bec7e18e9f042607844f1c1571d7d21ce7a487fd22a62032080c02f00ae012c02a93311cf236547158101005e203677d85df80c60202080c1011b9d11e60ac8f2282031f1c84590cf25d2070c2db8f311d7e1d0c7a240ad937a0d3c1b0825f0a2213fc23c80ad0bbe0934080804b08c221cc4f193352256103c76c880d1d9921ce27f804b0a2211842ef824d10e6110499948738096011c126802f266a385c439933918fd21ce2d981b1049a3b3494a83c90fea1fe43e9846b1bde025403480b115da040c007480d8b663162080c34f06c2097c4de80ad0bbe20346c292cf08824cd46bf85b3038e422c44288731b221a9c08052cf815a11e44de834f06c2097c2ef932f101a09340179333266a071c3fc87d3259e4d1e04a80b2a667144427f83d508c231fa406c9bd015a0d3c1b0825f0bbe4cbc28884ff26660f54220846110194cce99a8d7f0b6610046c88d8518b31a9c2eb83e1038d20364de8479015a0d3c1b0825f0bbe4cbc126846b1ace3164406532f849a0d3c1b0825f0a2213fc997480d82da2e6c6bf8055101a35aa997c45f26663622967c46b1acd401e0b6816f200d44ae99c8aea93c709344f150078ade069a407c16d173620360838c868bbf00bc6b1804b0092011c6dd93311b5e20346e5873b1b4e36bc6dd834f06ba177a406c5b10d4e214c84588851b7e04062eb85f8815b02b40808dbe8bff17fc1ef4101815a26f40178deb1b96018c04087c720ce422c4068daf0b660402406c02f02e205cc84b80531b76369c2d89007109e371c3a08dd682034cc48678dae815b11e44de802f069e0d8412f80ad101a203c0808deb08d637ea6f5c0630d4e169c2eb92ce8203018c1e4824d005e02546f58c591db2015c02a8e751c4e06c40e387f50ff2003c3e98101016137ae35385a70bae44ac969480f805e093477b86a71bd6200c407829904ca4cbc02a8e1b08d637cc8828e8f0296055c2f790771c8a0bec758532f8a2213fc23089e31d9937ae2d3851102e2141c27f850d02e6419c84581c7229a425c33c8ecc901b20349a38deaa0d3041c70d480d8a2213fc22f80ad049a26f41a7836104be2bac031843f26723c3c02b86a725c60012056c9bd005e20342d99069265e144427f845f0b664a543fc87d30fea06c4126802f069e0d8412f934b005e05b45758a9111ce10fc99c80ad00aa003c0808e1ea69700240599347887e3bb2834c80d0b664a543fe915308f226f4017900925a6018c2358df29f7f11ac6f74deb849a0d3c1b0825f0a2213fc22f8aea90e710cc7df480d849a26f41a7836104be14440b884ff02e620344398deb212e014c10e846120d2110475681571c2d41a630d8c7e9c671b7c0858e329bd701fc62ec74904452706878808090e709341a7836104be2b1a406c479137a0d3c1b0825f06ba21cc18c89c1101a014c7a5873b05ad203683c880c938311e44de821318ba27043e4846b10920014354843f090131764de880d9bc60254126802f13821f1c3e880b308822032439c8730426085c731487388f2179c1a7836104be05c40b99079041621cc84b8f4b064e37ac7568c59888241a2439ce631cde38e43a681531ce1177e6eb82db09560af4633447986c2177c13289bd069e097c62c802f18ba1a7423c8d63009601246dd93311b5e16c414c90cf2116203a23cc69d049a0a644078479211621cc0e39335a66a015c0258d72a66b35fc0248e6698bb144427f8dd31b320934025846113c63b8262cc36106ae177c1418265137a00bc62e933118b216cc86787f910220a6434e8dd31dfe4cbe031900898bb0d841ab85df050626f41a7825f0a2205c427f8173212e1184029817302e2425c132802f18ba4cd434e817302e2425c04087c70f8a1f2483390d510220a641268dbb1b4e16c4803884f1b8e)) (q (ReplayFast.packedGroup 6 0x2b9c1478b3e87c70a341488af283c32b840f08b0882031d2408041e185262bf2080c0ad0d7a161c60d817302e216ec33385990b3600b401783e303c219a41b08357020228dc029828313ca1e6c30f49e58816472c4f287c70f8a419c86a8e071c463efc76a4e079e063d348178e0693cb02044f28e569c47213c8cb8e2282030d3c1ae8c1b05aa02b41f1817302e21af42dd86670b32166c016810100b1306e05686bd0ede161a5dfc5dd22152796040806302ba3bca43ccdb71d623ab473180630b724022406cddb1dd23d24742461fa0822cd21f1c5bb089a10041f541e18cd202b42dd86bd1ac607842c386650c3e163c0b981710b361664016873b1afe366443c84331b0a17741f1821710190f8e1f18213177d0f8e6bd8d9d0b6a00f41e3834f06ba35cc16a81b104920ae494a8c6d0fea1ff43d6908f0db60f8a43ccd7f1b3a16d46cc836106ae35dc141826f2396359c03389e51aee35cc94a887922cd27966ce8d7f00a635ac2558b0283c335fc6cc85bb06c20d5c4f28a371aee0a0c1378e33043a078494e8d9d1ad612ac60d4e33946e35dc137876f1af606e46bf8d9d177e38cc02981d11ad612ac15d8c9a9c6705c40b98cdb91da00b25dfc34f06ba3d2c9a2805305ad28de1a7835d0bd6084c7a5934504161bb4029832705ad27966cc86bd0b7635cc46784330cce187c2dc81b1078e3d243fa89e50f5a17746c249e58ede3674363872f1b41233e2dc92950b7200f443ac9e50ff919a633488cf10e927c601a80311b5d233e05685bb2352121405686270d6616ec33288cf0376179c1ae850d13e21cbc36b89090b4527c63b78664919f179c3c3874c90eb02b433491c1059a372c6c88ed9006221d473a85b9119e402243acd9110ea233e0318ef690eb171c8d4843323823b6404087c720ce0f7c2ba910b1ded1cd602993028cd30b341b0834f04b219a439a8dcb119e05cc0b890971db20f1c01889f11dee018c43a808104ca1f1423591e31ede37ea4f8cf1f1e7a3bdc4eac06321ca0c22467cef700621cc479e85e100c605c40b780810f8a435443182fd23b6392a43ac03100c602043e291e321aa1f1c2358dfb22160fdc7e1809501a615fc74d8449041a04ac72547358cd21cd439787471b8e3bcc79680310bc2442a39ac72f0a1a136428384cd0bce0d3c1b08259015a171c0dc86b30c4e0d7439d86d70b461cd43a68fbd091624843fcc91b09b6245239ac0190e76179c056834f06c209642e386b30c4e1e1c3318735207220323a6c36106ae1a5423582808e6b05c40b681e50232186c51b8a4113e238cc4a54669859a02b41a7836104b205cc0b890970372358c6bf8d910cd2363439a802d00a6075c6b584a70e5e36346c2816d0a0e14346d084cd096a336c0828bbe8e6b19a42f3817302e2425c2e380190e6a35dc109820b216a0c9c39781710a0e0d5c1ae850d02de13340a083108e6b19a46c68d850a0e143439a874d1b42133425a89a48e9b36346bf87291b3a12944d147358bca19a46c6821d1af6471c4ea8da08cd3179c2e381b90d66189c1ab835d0a1a102c39a874d0c3a3ef46d08d7b061e42bc7a28d76859b19a4934935900620b3499f803102e605c484b816f1dfe3b348ab888922a60204030805f26a63a3c8558e44859b19a43fc926926b200c40b98171212e02b42e381b9059a05b431392e31d9a0f1c2d5846b1be6025402e92d30f8e1f1483387d1105a478c8fc83df10ea03542198e8f04ca199c2f78209048207340e580b1005a046470d81030216233c22452e38cd249a4971935982e605c484b8dbb006e4d62934c66924d236bc01a9359a67e36fa926cdbb238317148e047f98cd21fe46e186ab24991fe6334817102e600c493490970ff21aac7768ed100c64d3e2d5808122a6222489c52698cd24b8c93442cd8cd21a5c166934f00621fe499f92698bea144428384ff0a1a453416392d900c2017402f8eff1d1e37cc722907924d20bec11653579d9a39c473347f9806217d4288817109fe05cc84b845b082e1fe49aad33f1d991fe601893551dda175c03187f8a6ab06e40b8816d02e610f489b8a35185e2ecc2eb802d03a2014c66581051c354d46055800ea69f1a5c926c17102e636fc92685d700c6425c6dd80370ff321f487642cd8d2e19a416680ad0d66401c3fc52e380624cfa926cdaf1b7e39c603192e28ff305c40b98dc71e4e3bcc01885d325b2018c7388081212e454c76a888921d919a61668d8d200e1fe46cc86a10cd235fc6b1924d1b114d2e288850708e14b5e04a91d88ff302b435886691afe358c28884ff0ff2362422d86ab087a2d623fcc7f91b09476e259814093ab1ac431385ed0f0611ac34a8d6704ca025403491da8ff311ac92980691acd19a66b180ad06c205c41a78173212e09646b9824925b2366431386b10b8a0f3c0b881730cce11346c486ab190a2754306c3e700590b360b88173059a18346b18d7f212e35cc974908b110a05cc0b890971ae616b489c8d848c1b18346dd86690bfa42b43558ee11da21fe43e290d51d9a0c248f98ee90e4e3b927dfc15926a6385a3fcd2d31f7d19a6018888922a602040318ecc8c1b02b41b08171069e05b40b9909704b218346d785ad006a1fe4442908b03920ac40a981591b56369c02a86688ff305cc0b890971b5e16b489c8dbe8c1b) (q (ReplayFast.packedGroup 6 0x404204934a8e6b41e4239411982024d2c08c8409a0f2495208cc0ab020206ec4828dbb269602b41a7835d043208541088dcb1b6e36bc3558119008e02146d382d3056e1ac46674119808616ac0b8816d1b7e175c95288852116072486282b10232369a160cdc304920012080c36106ae05cc0b7925502020a0c0734101a4aa0b041a783610e6a0964080817302de039c640868515e610243558ef69903144428384ff0a1a36fc124914c9767397c1368de2920b05c40b983cf009600b2160c5110a0e11cc5d9834f06c21cd412c8101015602b428884ff05824d2c2048c8108b605b44828de7168a2a6c0578ae89bcf02145478ad3015e2b1a482c17102e62412640c17102e6012c482c02d242a05cc0b78e750d56039c3428924881302b41a783610e6a096405591e721a6012c20491d2858336cc6d78c8121a6012c1608dcb081205c40b989048583489c1604c8182e205cc6408dbb0b8a012c016859b24e2199c3588dd2990317949388dd323ce49246e54bb3a4aa16641a783610e6a0964056858b0a2213fc1e7845b0cce0d5c8e58b998d0a0a0a39ac5110a0e11cc080817302e2425c28884ff08b602ac056817302e206e4024802d0b32171c288850702de243c07384710d0a198c494847f0f322482080c1011dd90f760b881731312262c01641019d2605cc0b7810101ce0b3613281038bca01bc83d41019d26370c055836102e20d3c1ab8173050237dc13688ed11d600b402482590cd20012055c1010156362477680630e6a370c16683dd0a22141c238847323423a4c5cc8fbf000902ae05682cd02020f74288836102e20d3c2838173015610cc081873508e211cc8f38259212e2e645d9843d1d9a31768d08e8a976736fc8d08db28e6b05c40b989f1212e187a081c0ab08660b3408083dd015a14441b08171069e141c0b98d63087a35fc84b8259020502ae05682cd02020f742dd851102e2141c27f81730156358c6c287351ae6425c22d8d7f007a4d2c31386af0cc611cc3b78d9d0b6a0f7c41890d51f8635dc5ccc21320f11cd61a783610382096405580ad059a04041ee817102da1cd46b5934b23ce43ec8694735820214442838471069e0d840e082591ac6092405682cd02020f742dd817102e6189c35785e723ce19948698735079e203c20283e71b1a00b44e884a90ede3672407cc5d0c3915ee33784708157040416683dd015636fc031817102e615ec6d790970c3e36ec306c0810f8e419c8d783de8af7018c05685bb06c20d3c0e0803504b202043e387c50f92419c86a8849256236ec2408dd30c4e1abc33287351f8636ca055c2cd02020f74056851106c20d3c27f80310af607046f382590156116c76691e7255a3b82055c101015615ec1a78361038209643068b9926820154407905f1c352e661e7834f06c2070412c8101015a0b341ee85bb02e205cc5cc802d0376166c4e386190cca417c0188e8f00c21dbc80485b71e052e661a78361038209640b6805507ce2e64640905f20d118360b88173131230544c58c130c1a434a2bdc101059a0f74056851106c20d3c28384ff0a1a15ec12c914d00c600c42dd92ad010239f43e286270d5e479c86a8e2e8af702ac0188101059a0f74288817109fe05cc84b845b0af63b345d98213043a3a3c7588061199702043e387c520ce20b41ef85e30b6a4ce25d9c17302e206e40b68c15171e267c016805303ae386c0828c1e8af700c403190e500c604040b98171212e00c416683dd01021f1c8338bb3042615ea5d9c511020213fc22d8ad28af73f0c881916d1d1502ae08080ad059a0f741248ccb0f8a4354055857b1765120635184809767144428384ff0a1a453473180631c46085c73791a71c72218c74240ab99961f1486a882d0f8e09241208031020202b416683dd0b762ecc05592ad0af639f431386af23ce38be33290d30e6a388e7e18e5e8e6b0f3c1ae850d1c4643e22bdc2410a2205c428384ff02e6425c22d8103a3ce11c2055d06704920904288817102da13fc0b98e6b212e116c76691e7078e0f7c77f857b0b6a459c7818e8f0e6a084c70d8b8f0156040a5d9c101059a0f7403180611d1e39ac109934500a62eca665c2490482040416683dd25aa018c030805f1d1e39ac7228213268a39bc0298f169767055c70d4a319cfa3b0c94e8e2e87bb14440b8816d09fe05cc6e58d911e1e3bdc01883c900c63fac66582491cea06e484b845b082e3b645d98a31146a02ac01680531c4e48b4081d0670892040c1ee4ccb9b9636447878ef71fd614440b8816d09fe05cc82f8e750372425c22d8417176631fc51a802d00a6075c7138105199542ae87883dca0bf018c0188fbe9fd7018c018817102e610f476c90971cea3efe8d790089bcf379c7a44f4d83761cda7a2c16d02de06a2796c2590b0d3bce99d8db69dd305446db4e578a863faa39bc5bb06ba143431385a30e861cdc36b4e33810243dc8b34e238dca1cbc36b4de7a0be4522334c24915c1040616681011b9619a479a8ef70bba4aac6c84c1b82e205b4029920a820304043349348946f36cc7518e8f25ae379a4decdbb1b7e371c8cb917f1bae1ca46ed461f806200dc6dd410182e60d3c1b0810104b202b435e866902da0d5c0b780e7050626f47de41018c3e04024f2c7a5034d187e0b6816f090e069a0f0c1e107c6) (ReplayFast.packedGroup 6 0x4a4088841888f30564715412988f238ac02a812908f3358c78980ad080636541ff847882534cbc71540ad815a316477d83c900f6393c03c8dff13c6365435b8edd00b6358c789816f049e373c01892d3012a2adc4818ad10f8e07e422481291649316674f89e31b2a1adc76e8d631e263bec2f2824f2556373a4f1c0ad1ac63c4c283850d00e6401c77d8e4f1e46133c25b8b488d6f02b44f180751b2a00dc03c8dff1df6016c0088d631e260d841a7816d02e602043e387c520ce422c86a902f1e8231642ba85d707be3cc421986b71f7a39e412d90cf01964cc262cc0ad13c63bec03a92bd1b29278e05689e31b2a00dc6b18f131d3e365477d8c5900b617940a98e4f00ee37fc461886893c73a7c0568d631e260d8428383570a1a01c403990071bfe0a0477d8e4f1e46133c13684b7196121ce0ae8ebe8223358c43940ad815a044477d424f80a2113c88941119ac63c4c4f1844f1dba10cc0888f31049e47446ca424f8b56175c01b824f07bd278e1b0834f02da05cc06280c9009e096a127c063049e20c2088c0ad022236546bd8d9c82232b4405681111c56387c74f821713c5387e1b080ad069e04447158e1f04b639e46b18f1300c237dc418882d22ce462c7a04e1f843a278a088c36102e20d3c0b6804d1c3e096c0e581109c3f05b40b980c29bef358c789928b1dba00dc0b68de7819210cc9584d9d808a022a6bdc361069e05b40b9821f0156096c02280c29acf16e402187f78fee433a6b1cd671ac6373c23e8361069e096c288816d09fe05cc06480c300a211626b3cd631b9e11f4288817109fe05cc0278d6708fa1444283847300e236546bd8e9f1df6358c6e792a300b6020401991751c5535ee23e85110a0e35ec03c84729af7358c6e78173009e11f427f851102e2359e84b84592225358e0548d671bfe358c74f80790155358e6bd8d9500c200c46b180809af7359c6ff80a900e202b26b3c0cf08fa49526b1c7c521aa3f0c77d4ccf8a860642651c5a70bf1305672981531e4d200e294837b0ed51cde09787011cb515de80d83bc87c305b40b781a4852b02ac2bb8d6700f235dc03b8d6f052a30541f0821d1af60b946b187371b2a09341a7836104be0d741ab830d15c90f8605585771ace01e414a834f06c21cdc12f805b1b2a358c12688031aee35cc0e387f5105a1ad41f08d631b2a093428884ff1b12117c354843f1911305605580110aee359c03c8295069e0d8439b825f1b2a358c1268d851aee01dc6b7816f178a0fec6b981c70fea20b40919022900735dc6cc869d07b91cde14a80ab0aee359c03c8d7700ee0d841ab87371b320a0c137872f10051cde14a80ab0aee359c39b80771ade01e46bb8d85236a35ea39bc01f0042179c39b43dd84de45dc8b34295815615dc6b38d8500f235dc2f280771ade358c00f8d91052a09bc6cc83dd1b121aac43291371b4235fc2f68c150c4e219c6ce85a92135305605585771ace0f746c480791ac614441b0834f02da13fc0b7825f1b2a117c126843f182a31fc115912b08350f7605585771ace01e46bb8d63052a09bc1ee42959ace01e46c88ccf052a08aa401cd6f1aee3614283835706ba14346d0831709ae12fc362c2ed19450a566b38ccf00f235dc02d8d850bca07b440288111bce3654401908b25d235cc2e3801102da05bc14a82412392079a14acd6700f235dc02d8d850bca07b4402881105320a5435583b90d8a3622667c0791aee016c6c285e503da20144088de71b2a004466782990d421aac6cc846b1b1115de2bb8d849bcf093435382989b7710dc40a4ccf848236ea3ecc16d02de069a3e7c81d10d515de2bb8d8d019e14440b6850702de069c2b784728aef033c288850708e602ac6678d7700f635bc25b84d90a0e14342678d6306c20d3c3ec826504e236642bb825f1b2a09345774577815601ec6b1805b06c20d3c3598de70aee364410982591ae609243e745778c4e01ec6b784b700b600842eb83f7107a2104845888925d247cc6b98d9d0b8e083c87c8d7b0d9636842bb85fa9bcf17bc313869500f635bc25b805b00420d7428691ad07ee20f4845814f1ad6379c6c892e91ae6171c94790f90e321b5a6f3c6270bde0d5c1ae85bb1e9a43e438583108fb302ac6678d7700f635bc25b8d63012a016c06a87d9107e0fda6ddc249258a35ca3e7d1c11ade12dc26c85070a1a133c64187cf23ce10623e7c433089a35fc01e93470f9e1f4c86a883522da0ff2667c0ab0bca358c04a805b2119241638684cc881305c40b6803313e2482c6d343e1a2ce0f762358d98858315cc23940ab815605b40b781198ae6069a080c5c50096100c96740ab815604049a5811905823c3c10c8408858302ac08081bb023205c40b983e105820124016816d126e268c08393531c3d0b0608c8dc302020f8405581bb120a144427f845b06c20d3c0b6825905820f746f38c1287c302ac08081bb120a046476885ab1b8602b49a586270a2213fc22d836102e20d3c0b98215042209641608005252a422c44283e1005a162c77686670bae1a5c87643e1800a3ad41a7835d008e387c16982b715c5046605581010376241408c8ccf043208441f08ed91cea233e21e88ce90eb21d486743e18a22141c27f850d0d560f8485991371072175c3db92e922990f867668e670bae4ba42d683e0999f))))) (q (q (q (ReplayFast.packedGroup 6 0x4405586270bce1d343498cb0901f004405580511b5e07a402780ad000616ec03f8da5082a1abc2f3880e9b5f1d1c0014dab8bca41ea6d2c02f00c202043e2882d21aa459c7e18efe9b2b0d841ab8283239532c600b80190b76189c35785a30812306e33180bf0cc92f1608481071529003e0dc804f0059000e001800f178a3b6401b80ad02da05cc77b8063183639d412b804f019610cc3064c1b80c62f1476c8c1b009a389c2dc8063006e02040ab87c71d76419c427928d1e721d1478f4c1b978a3b6460ac5b9006e05b40b980811ace1f1c12090672596032a5e2c0ad100f1714028925a8e5b11e4056407d909e01f2365c8850bf901f673e8e851d02189c36585c321f1000e00780ad000601f4000802f006e00d401982c70bae1cb4355880708ae4d5c70b825726063b94491d14b243d201e0b68173100d1cb6056816d02e61cb4403c0cb04ae48d4733407d80fa201c3e3808110d3016c4024807815a14440b6850709fe14340b990672116201c9aa90cb0866032c120825710d1201e92e80ac80fb02b40088051009e248c03e8433100e419c8658ecd0e5a399c4c9c6ab1ce1248e02780110a22141c27f850d0482201c845886990a64cfc8a64807a45a20160b9816f00c6018402e8e8f1be609f4073407d82da0322001c00f02e205b40b7807d0376000c99f8eff0ba61a8440291571112454c040805b00be391409f82fb1d62055c8c08e1a900b02b40b881731d9a0f3c028802d058e016c970472d88a6115c7684003837602b40b8816d02e600040178003006e00d401988050d420b1c8ec872d00f200b41e793571c2e095c98180cb1dca114c2d492091da10b1e288816d0a0e13fc2868173229a0b1c766480582da05cc77082c71cf91cb60b681731bde378c163c4570167095c065407d80fa176400780b31dfe0b1c017910a858f02b423c934a8167176403090ea80fb003c03f80ad02da05cc7478ea300c61a847388e5f0b8e1adc12b804f0456079c06582cb08a63a9c74985a92411003e055800f00f201f40598db31d1e4ab475140b38156003c03c807d058e01dc40280311b7e36ac0598dd3137e05442d48db70e5a375a402c0ab00b602043e2882d21ea09bc05580771dfe394c60a886502a23d4439c8ec2858f02ac02d8dcb1d363cd40188e3280fb003c23580ab001e01e403e8ef71b963a6c069c031234101f6055805b002201f44039153010200c4019932f1b4d01f6007807d01a602b4055807700f20b1c2eb910b00620a6c05942c7801e01f406980ad015601dc03c8e8f1c8a4514783829b8bda06c2069c0ab00ee01e402d826501a63bdc7478eed053643d2069c0ab00b60f240698dcb1d3600c42f2920c81a702ac02d807f02da034c14d90f51b6638f416386ab0062397c56d8923154a020411587c50f92306c4088e11053203a49a8429b82da05bc4028811034a1aac1dc829a81a7370c7498031118643d2059cdab1b6621946ed407d8d6202b2007c0ab00b6008405685110a0e003c2e3807d1dee37cc6df809500624b4c3e387c50fa220b48f191051d1e01ec72280d301aa09941388eff0c4e17bc87c80b303f22f14313805b0a22141c28684730812264c33184d7090a46aa204c1b1040f0d74286876f0dad02ce05685c70156008431390f90bde007c008835d0a1a07940f19255040e090435980b322e210cc38c86630de21b5a03ec0ab00b6004403e85d710d201ec95585d71b4a458c6d584091dd121a6055805b267e00c46d2909f1b6504ae21990ca80fb02ac02d8dcb1bf600c404087c5105a01f4725807b1d361794434407d815a37ec6e580ab25ae3cd402d803101021f1486a807f023a218c03e8f3d0bde04ac640c26503612f1635984729327189c28885070d2a198c23984850e321c5c8d580d28363189c3c186b10d2904ae02d803101021f148f18f6e801f02ac02d836106ae05bc87e89f101021f1c3e2908b21aa32041e48cb104ca0a040ff828700f607d40078e751b9637ec72581b12012092404a84490aea2f1409583fc801f0f24055805b13e202043e291e321aa43f42eb83fd1b2a378c6d78e39012a0344095812f1326003a6cac0ab00b639c42eb80ad058e1aac95e924d1b85320677b8c8110a639aa658ccb113e24cfc055807f044e07f403d805b13e202b404087c521aa1f1c845801f1cea372c6fd8e4b1e92402496b88631db216dc79a8f3d24423ce2658ccb1269135ee6f1902f1cf9358e2c291a89963495405686b3159243f4563828f15b5102604092d308113166835876a93c721743b54903889a222a35bc04f0d6d21ce39083168f6b1ed48f446b78b8e095c0f1447988a6444a205c045002202aa13fc5110a0e0442094c5110a0e02ac088c07108e502b60568d631e2609fc6ca8efb081e3cc40948edd022239e42dc91ed015a358c789827f1b2a103479181291dba044473c85b9008605c40b6928d1c56011c089427f82da05bc13f8f23034e358c2b78f1284ff1adc056807f0252136420c8efb00c63b740888e79008609fc0408d671d3e1f1c120807b20ce37dc0554111815a358c78981111e62103c2058d951e4611e494e887288f302b40888f311ac63c4c2058f23081e11e46ca4111a6a6358c78980ad022236542068f2302523b7477d85d7242238aa35bc1531c9d0446056807f0bea) (ReplayFast.packedGroup 6 0x35dc0818d84823f0fdc068c0cb000601f46c68295015a05b42298479049e0324017804d009e35fc1208d6b254e35ca03ec40b015a05c40b980d1015611e48898457023e06ec016807d0432238a08fc40b02e605b406880ab01860904056911308ae10cc3a6816f02524494132811f01d206c2094c0d10156102c056874d02e60d840b88357050204a45d988eb19b504a6056840b01a202ac88984570251034606880cb0a0e143403a808300e201cc267835706c20a040b78ac915562b5c09281c081a3032c06880ab06ae01d41b0807105022bfc283850d00e6133c0b79287038338f41368dde825305cc0b680c30482444c21980e9040d034620580d1011101f688980ad02e605b4061824108661d3403e81c11cea3b64074c5b901d1034620580ad08f209fa065d00701a2000c0658129015a0a544198d7f0b5636142eb85110a0e3624952888321aa11c42398fc30dca35da068c0cb01a2401c13f4129a00e1d1c0018d9101961444283811101a3474405540cb8e8e144428380d10196101c206840b02523bdc1638e9b08e60fde28885070dca11c2163c2c702e605bc03790b11bf6201407342c780ea01c474d90b11bf504a616380ad02da05cc2bf8128858f04a4288850702220702103cecd1d1642c46f741c182da05cc0628433018609040b881c1005a0b1c2d580e9040e0012163ced1040f1aac49441c182de06ec92a912504ca047c2d680e903633b340818e8a823f144428384ff0a1a45340818e5e81d3010c43a40cb8e8e000c14a8d851b22032c2eb8003052a0ffc6bf85ab015a114c0b684790192013c1208d730166422c44285fa81a31d1c00180ad01a203a414a8d851b2235dc037811f049e1acc6bf920f1b31047e00180e90e8e0a54056841700a201f2074c40d025203a405640d1815a034403a80ab01d3011403e40d18d2e1d1c00180ad02da0a546c28d910bae032c127845300fa35fc064804f21da09046b98885211602ca065c0ad100e105a059c0430b72433a03ec16d02e6030c32c80c4800702b4001807d019602cc074872d0156016c04087c5105a034403c8e8f22ce11ac77f40d18a0e03a427f85110a1a02b4001807d01961004766872d1b7e02cc055805b01021f1c8458f49229a1f148f1882d078e0d841ab8df30812025477f828722ce09c474780d1042601ec4c6811f1c89032e288850708e203a405680030362032c3068e6b0bd606ec03e85bb0c4e1abc0e08ecd079e115c2d183f70cc507064348c14819703a40d8807d015a000c0b681731d1e018410381c10d6e095c163821d019600dc75884331995081e0748e8f00c206c403e80ad1cd630544078ecc836303a40558eed0362016c00f8021015a000c2dd8dbf006202043e2882d24aa01e474791671dfe189c35785e70cc6168c1038cb0881302ac2048706836310cc0d880ab00b603a400180ad1b7e1c1c01880810f92212430f41b1886602ac02d80e900fa000c0568dbf006202043e287c9105a212430f85e7081201e403b8e8f1c8a06c48ca8f068c3f120477f40e9800603a40188033101a187c4f88da7231e4a74779480d815a01f40748035006e20344078e66901b02b403e874d82da05cc2bfc257018502ce01a803702da05cc200861f1cce114c05940e980fa02b407484790afe4d2a306c2130d6d15fe07480ad000616ec28386270d5e15fc33186650866114c22b824104ae183433686e500c6359c62e46e582e605bc13e807901cd1836031860d1ccd15fe03e80e9015a05b40b980c50cc2030a224c021220d0fde2f386af0c4e44c41038479196103a603e80ad000616ec0558021003e203407486270d5e179c2d1840900f20fdc103874d1961081e3c1820687ef02ac056800300fa2034074840900ee01e42dd86270d5e018c04087c521aa198c031846b23420fdc8698e3d096e101474b44098156007c2dd85e70042189c2d186af0a220d84283835708920a0423984850812198a224c0ab003e16ec2f380210c4e168c357835d0a1a1cbc36b86e70dca42d487e866481d3018c04087c5105a1f1c05583c90006144428384ff0a1a365451b807b221615d42bf85dd1ba6380c7299009012a11240748151146120360558003015a1c1c9a580ad000602ac383806301021f14416807d0b761af42008d95146e17ac03180810f8a43547de8d7b0f8e422c833861d042e21e49578e070e821ca44de880d1e92275476a4a37946e4cdc8a14d95815601e48d08d948e0f007c01085bb06c20d5c31386af0bce168c30e87070d2a32c423581f505011c1e1ae850d0e0e1cec36b4cb18a22141c65886948363144428381b11963038c239480f88ae444a200c401266920161328daa80fb01f4288816d0a0e05bc08c847080fb02b4001880f0bd6141c2888011015632c413e80190b7611cc22991a9100a09047a6804f009a01440178daf0f8e422c03e8e171cce070c756407d815a000c40785eb0a0e144400880ab196209f400c85bb08e6114c8d48805048219bc027804d00a200bc03e8d671cd501f6056808122161f1c2ba85e120ce422c8678e6700fa3832407c80f002202ac0278051005e05b47458e5f1d1e018c0408d670f8e09048338de69b2b2efc751480f8022000c05681e900c2203c6d28d95266e36bc3e2882d22ce07b42f28efe9b5f00bc0404da58d7a)) (q (ReplayFast.packedGroup 6 0xdec294840aa34f22fc3b651959d4e493a8c7c4f709f611ea8c5c6c10d6a11d28c4c42708f54616287847aa3031cec16c517780e604fa8bad0c1224a097a8b6c54b08e1394e2a58e52a2c7044c169515d80e2453c043515581fe0b4a8a7c01301cd04be2a083a506e204bc7a842c385860d9a8a5c8bd0f7e31728a4c193014d450e1c281d7021e0b4a899c2a30e1e0c3a898c07302893cc61bd8f30a257011412c5017846a0a0482680cf0cde405c667511380e601c40cd5107802a051287ec075041543de06689f0a1eb08b411290eb80ea4482874c07524cd4396072911ea1a7477c16c50b9808e0b6280bd01725dd208e09b88228d130ed434450b58a7e369284fd1472479426e11a8feaa1330ecc8164dc38ca6370a7f5c3b31fd5423605d8258a0671374819507b8e2a04ec188507380e2493a341c54b07621c84341506b8a8642fa834c525087e1daa37fc6f90dfe41963d6915ca0bf03042989218a04342a42674fd185463c7c3ea875b1fa1407e1c9831f077940368158fb71cbf03fc72f4e978aaa0edc74b500986de1da2803c7210f091a0e34187849fd71a148394fd185461f541d6875d1bad373e1c28dcf05a53f360e5825c8d1f185420d46898d1e1a247354fc7884e11846fb92d09f831a4477684749f7f08f43194e539ca6133a7c4c1d105a53a8e37a8f7e9d2f3a8c74b8e169ef71dbc16c4f6f9bf6232a43cc35306b621e27b5ccb11ea3405c0c74f4d99623dec0c74f418aa61a147a04f4989f214242304f4181ca471279cc1bf1cdd3c3e1cc8f0e9e6b4bbc9648cce9ceb1a4c73a4f31a03a1f8c1c28529190213fc3b58f2786b63f42791c75d04720d9a78fc38503b21bbc16a4f178cde033c2a591c49e2719bc3614f0f916622fc5188dfa9ccf03047334f038db23642753c0e11d4d3bfe0e586350db215fa77dc6170396089277bc5290ed53bce80e876a9ddb038c8c24ee982e20a948164ed98a520dec76c81789dcb183c377874e9d1f037c7474ee1821e4c4276ec22500ea08b276cd04b1f6d3b56247926e9d9b075c88a4ec380f6082275fd0650c893aee086810f00593ad625591189d630e141ad82c304b13ab624f85129d4f036c0164ea3841a21fc03c82f29d3f186c1fd4e9b89ce134a74bc3f910fe01ec0cd4e9386b60d3416a4e8f81b200b2745c3d108f53a1622684189d030a9c36b47b58f6a213a73ec2d505ae014c0f14e7988c20ffc22f4e75876a41ba319c42d0c6539be152802c9cd70e148169045054e168a733c5310311398e35b82da9cbf1b6416d4e118e3e384272dc1f501be0a12729c50908e1392e1418e4b050d393e822925706cd392e03c820a9c8b0ed48364e3d854e0d9a71cc3cf082538ce6e782da9c5f0d9c82282390b4538ae1e884709c4f01ec43f4e238aee42fa70fc41b0826012c91e46d18da2168a70dc0a3047d385e2aa83b70f09384638c85a29c1b121422e4e078e1e3dfa6ffc393207937ee3e083bc9bef121490c4df38716030412f4def871603048214de7875e0d9a6f1c12f0a82063a6efc63b25b9376e0e9822c9baf168c3898201061d374e1518d909b9f0d6c13047138e161c4c2d14dcb8cf619fc2d14dc9854649926e3c54b08ed370e1c281d90d0308d412d467d8cfa1a042d14dbf8eaa42e26dbc40f2321328e2ec8ca29b670dbc9914daf80d246226d5c5b924f9369e2eb92a4946f172451b4da5874649e24c6c42713191cb629c872c8293174c0a44da18b524cca6ccc541265536561b98fcc9b230e1481041c3807e070a6c6c0771f8105ae021929081df05ac0774497879a125a150c1b705411eae0db87aa846706d411947dd87961f72212c3cb0849202e1e5880a9ad70ddc6b54cb18a8632c21b8c39f06e12ece2a38bb289ff0dec27f44798a5611e26c4c0432561361603791429aff148494c484f8082213a431c06d10c527c62a989f0858f171c16341b18b9206c26bdc05724fd0be610f82f89aef015c7e34d738eae05b41c787710cb6192c28984990b4535be28c847f0abd35ae29393289acf222c419825899b715cc2484ccb84e24bba658c3a50ef932061bd85290fc640740bc901f1f6d3176290810706f605e260ac1f322650dc629f83709767109c2438476946f0fac29893129463150c80c88c1031e0ba43be49f1876603940cd49bd8a7615724c6d15508b521e6152860c90eb14e428e855c90d337246e38512901f04ec8fe47b18f62063a406c541024a063a404c4df09d9201629e87550abe42e4435866f2032447c06781908f9315743a6d0b70ef91cb626d90328e0f0eb47b546e5a176157a30fc35b0696072c12d460d85060a1c04e900c8aff0e1428f82d48a230e1419981cb0a3e408227fc52902f511e6213848708bd102e0bd87e9117e1daa204c0792241100602a91d287ef1f0c0c843578912486217ac1cb04590bce1db914e858f013c12b81e6852b170c9a6427f8bae16ac89c8037110a220c83390d523f2093e26e82fc840f0bd41a082f28383422c8fd41b180aa0fca0a4c5a71f1104a60399098801f05c40b9800e823f01bc90440d1a1d207b2065c4850cd902b6226866280fb01dc0a4400381a24954001807d023e36140658d8d00ee35bc03c8d770bca016c056927123ea21946cc88431b4220242f68c812285047e001807d052a05bc8928265023e) (q (ReplayFast.packedGroup 6 0x4f9455a51ab80ee01e48d553f78aae06ba9facb01051a2baa9f9c51b0a32300a9f8c51b20114f3e9e78acea7df146c28c8d0ca7db0e1c0b68e6fa08a39bc1b340a1870e08b40e8847b09f602840c453eb8cb2122482f53e9863e36ca57fc28d15fd4f9e80e92bea7cb2ab41468aaea7c700c46f553e1870e05b42cb8e1b1c7926063f8819092bf25c44af92bf13014f7e95f8ac2a7bb146c28c85171a7d4f6e0c4802d09f203f2987c53d072e4c3a9ecc50908f54f5e18f8acca79f4f3c56453d589c22d1a9e9c36b06de2bd29e8c28d15e9130629c84c0a79f0a3456353c3874220329c9c16f2786066a77bc37b0fc6407427f8ef701524e4a9e6cd7f16c10c0e7dd8302a797168c00c81e6a29f01c48a78088a7930cb40f980390e0d4f1e2e586f2a78b01ec83b53c3860a0d9a03ed3c100f942369e0925c9003008c15488008da707348464305860a1b4a9e0c023003a039a368d0350da2144a9dfc46b08251b4e07b86d3055d4ef627c913e9ccf0e2c7334781873e1e029afc3ad26bd4ea69d491dca7771c540a0410b853e042a9dcc05304b14ede1dc81aca7430aa49d053b5827627c29d9d3af0de54ec61b7876aa75f1c2424c84cca75b126c07e835f0a254eae24684eaa753007408b53a7881a477a9d2c5850b8e49a29d1c4d709d54e861968c14a73f02ec0c44f6b875a07cc1d28543182a3dac1875051a0a2189c803538f839a4e3a9cec38d06cd4e6e0e78224a733096431393978b8e198a085c37302164d629cac3b10aa24e44343878485e30c7417853938c6a09729c8c5510b4638443468784a71f02fc12c538d912e209a9c5c6d509360aba9c4c31b25a54d761d4837f26b94ce61d29338a70f0aac187538583e60eb480b538383e60eb48264f6f87323dba9c0c49d0dad206e14f881aa6ff0ecc072931ea5334a64111481b8636206a9bec75b055a0d9a9bdc023002a031279ad01911823cd245dc6df0a42042445d47818a7e1e029bcc3751bbd4dde9ac904b1afd4dce1bd9372a6eb0c849078d94a6e7231446582771bf54dc60dc81bb04490afe235924e8217042c15f536f839a02fc12e536d808a0312803c5850d2922b609388ac99fb0e4c1cc8cfc8cab0ec480343578a5e19541ab536b8d260a0a970c35b25c14bde30d822a902f0eb40f98329102e1fc44648cb125de1bd433792f6902f0ca41d28543199e063c067811d0e0e0d6c60a427786f6205a051c27701454da60f9932ea6cf07cc01c92fd03261c1a456c39f0e0222b41b8536583fe0a029b1c30105014d8611a904304b6013c2e081e49c8b1a4c722535fa03223047a6835b1e694d7611a8897118a1fb479a535b8a5236529acc3730a46042c0bc52bb8a52042c95d535793e23e5499753558fc6209c969c3930779225e1bd85290fc6407444b4f35874a3cd26f1c39d1bc5225e27f88970ed54a2611a83b325a540ae02b9288902f1f8c80e902b05763eda15fc817057d4d4e00a801d010d469e294837b234e13fa94fc04f253d4d16027804d05a5441e9a29107018d398e0bf8e628407080c0c453518c5211ea9a5c0cd26254d2616b805305a94d1600d8011018d4d060138019018528c61cf8a310fc14cfe2a183a5031d333e1d28ccea6774c4c02482d2a28f451c8665339877a406c83553378aaa03943499188a66b08ec05b842aa043152c810532f81ca4cba998c66f019e0a12997c68505094cae09b92b2a653170c33241dd821e077416c4f6f9ede1dfa101d323021e04347479317050a080c01652e18f064b82993c23b25d94c8e0de81bb05053f6e97783a50a863f6a989c2d3250e078a988c4890d854c0e2e386648f031c043c0522da45a1dfa971c2a30dde1b9c6eb51998eba4662970c275061d4b7e34586910b4508be46091cb0eaa0e740b490191182333c17580cf103a08bc14350f785aa014c87b52dd826e04c401652d381ca27c4955807b05014b3e16b92cb85aa4b2602980cc85d70e7c2a18cb105d6063a71ec75b1c794ac6026804f05b14aae14382810bde082a051c0a325bd3b8629883871dc14a9e8ee91d503114a8e24d85129f130e1c0878f88a53b152c8c452998c36022294ac7ef0fbe058a948d27905aa074c332507b8db203fc9824a4d875e41ea525ca4b149a00b2946c53f0e020dc426e8495024e1312945c8b30ed53d362a183a5203223047a6528785a6172c16b527f8dea135a93ec42f08f54886213848908ee19ec9104823875e208a6f3c2a31bcd46b62a084dd23591db6292863b0ed949e616a85c71cf949a6112822d00ea41da6b1c6271ac61a52933c52f0caa1dc2932c1d305a9497603b813ea4b7014489a52578a9e066a926c70f062149268138fb6a45b1efc46451a78fd2469a347c48d0d1d488624484770cfe168c99385c908b13b7605a8edd005948562aa9034a41f40ec1de47b18a821ec28fec52323f9482e291836d23fb041c0bc51fb80e201d414051f58aa640d2162c35b058a096a224c44920ed41ce91e9073010d47b61f9889900a209628f4c11d13e1479e1c281d72119478e1c281d7225545f68ee804722f9476e2f786949ed71bd408e8f6aa3b302d405351cb8cde4bba8e4c37b2055470624c87090dce3a028d7c6490c6718cc2d151ad892a1ec27a8c3a50a863d449775017874a405a8d5c2a3061940361bd900c8817) (ReplayFast.packedGroup 6 0x2867ca84cc80b315fc1f6863301420e143588dcf0d721ad42a980590e9619b485484730f5e0f4439e87310f923a046e5457f87da18cc35c86b50d6202842a980590e9619b42bf43ed814218cc34786b51cc6016405086330d1e0e143588dcf0cf619fc35c86b50aa61cfc399866d215211cc1f68e8107a21f242d1463395fe028402c85531c560bd43194007800e46c23e4c6ef0f9138ae74583850d821804305872f0e761aec23b8dcf0a123a043a64aff86660164319c63315a10fb671983ec8f9307642e7474d8b4608e48d74633891a11d2050c05901421afc358847488930e243b840a181425042101c74d0abd028631982030c2e08b40e88ddb0456154c02c8557070e0284398873d0f9213ac8e0880f08921ae474591071d9a065498444498d863ee433f867b08911f2631982030c2e08b40e88ddb0aa60164246866d091a0fcc20b42d1a1ce21aa050c6330c2e080c1168e2b25a202842138489280d028631986171c561e8c050868515d22bfc59a40a1840618cc30b822d1c561e5c3d180590f1a1b0c3e482d10aa602823e4c5531d1608b41c381d104561d3c883820d0aa611ec28484cf1d9a0e4437a847d27ba1f24a0e91cd95fe2ba23e4c4ed10d623048e68d1f0f92506a8e6d41b238b14ec95051079cb60ecc98b940a9c57123420d4633a82218cc10186b90f46154c0b78059070e38ac39e93cf1fd60a144f883b3263e4c5c1ad836300f6060416b4e2b870e154c02c86330d723a2c36087a3040605bc9e793571fd60a144f88fbf07664c7c98b874f1c560d6c1b1807b25c605140c08015262518ce3d18557035e1e8c101855300b20e1c31991069cfb10bc23946338c161cec35a8e7d1d160a9c31951079f724f3a766d24f00f6154c745816f08f6143c216842f047e39ba715c55308df473423d446d80c222da101c3c327ee0ccc3d1942b0e961ccc19383330f460e1c2a980591d16471423d850909f610bc266846d279e27c41d991070406400a236c285279d01663d193f700b211bc35a846d0d621ae482f857f00b21ad4731846c8aff106c20b873d113215fa6e7c1b92825216e1c2825b1d9a097a237c557035a11b41c2805908de19ec33f86b10aae065c0c9874b035e1a3c6e7885b06c638ac12d485b8aae06bc6e781930e7e065c07080db02de0e14822818110b638ae4848e2aa62b14cc3b8446d8aae1e8c0d687a30aae06bc3d1940d00b211b435c86b10aae0e1c9f08ee1280e14c41e7941f0e7a1a3c98a53e1832e016434293e10f46503435c86b528721f0c1168ddb1132372c20b942ea8731e8c02c942b8d0a4f3aa06c3c300b21a149ffc333279d4ff61cc8dbea3db141428784709c970d6c1518e4a9bcf05bc6f34647827e133a02cc7a30aae06b43d186470aae0164244865920be06ba02cc7a30c8e016435f86c123d94f6e39e82d6a3db47b407080e50326065c17a942b01b60e142ab81af1b9e238c79c93db04ba456416953db835e064c0cb80e101b605bc1c2940d1e721c9c79185f31c5547b60c9819701c2036c072816f070a155c19983270e661cfc10281af0be6373c4718f391e4638ac12e915910b538ae0ec81b901c2036c0b7838527b63a9c9ff85a280b3064c07080db0aa6191c8f685571c5650e436193fd00b2398e17a8ad080b31e8c1c283330e7e06bca1d80591e72398c12c81bd27b5016608780bb00b150ee0dc86b703ae4f6aa1cc7a30e921cec35d857f03ae507aa1bc36d02f5504e0de825aa813146428b8d069967146428b8cb297cb4afc5f253ed8a36145c53450a78b8e19aa323d1ed0aae502424484270f4606bc0d68ee10a62154c8538e2b0d86038477080db1e72064c0cb80e50a620e1c244864723a6386c8af93ed02fe142c07e8ea70372504c169543580c6494aa19d2b1224550c62708b38a8131e8c8f68557035e06b407280db01c2064ca04861706661f0c11681d122464f6ca17c90115fe23a29edc3871d763ce49ed54098f465022319c6010c161cec35d8e7d037e0d6c319542d8c6a000aa15d2f324b24aa2a14c5190a2e2d4a9efd3df15591ebe44583eb0f5e172416c4181830240d475d5427a7ea2cdaa12c5ab137d429e35d90a708b150262ab9408a847146c28b8d16a8430dac5ef541f835a0384a06541d89c2137c6884d4d89c2137c6a651eda3da1864246855706661e8c115822d00f2074420b841b079e1cf4a06d40d035d506e57b8b0d051a2d0a5dac51d0a32145c5da51ed891a1a3c30a874b0e7a105c8f6941a9c67015c71951ed870a1b0c93785c523da2264749541b891a185420b868f0e7a1d2c3d18d7b05b201542ab86c30b8a506c1f942c5870a0b12a0dc42708e2154c0d6541989c22aeaa0bc53b0f91373e08780bb03ae01646e7873f1c65505629784589d5b0a9475654138e7e0b6aa08c557281f1e8c0d74ead86be0a9c756540da816036c0d6540b870e3ce416b82d503723aeaa04c1ad01ca4f3aa03c53108b1500e10684cc8f8706e4a01418d8a7a1f0c0c6427b8b8e09ea986c53d261a0632a02c0130022039a717c3851c5d263e4c7828d13112f0628d851d0a2e2f02a01c1bb044550063f18d6a90b70e1442d53ff84a24df29fec5c507d51c661d88719270d1fae3f5818ea7f714f4986818e83e31d6415181f0a7f3064c07e4e33870a014402a8e32a7cb)))) (q (q (ReplayFast.packedGroup 6 0x42563538ca2941f518402b9094918711ac79b4865859a087474e88c31c9a08740808d931df221940a98f3f0e723c82461c2cd065a08740808d931186283a51cc74b1e41283e6c98edb1d3a3be401b91a091873a7477c80611186373496a90b10f8a37f486a9101096646da461cef900ae0f3c0dc90b11bfa01dc04e802d01e238a401991a0859b0404166822a912b01dc07888948bc7057479042cd8c0e0b32173c5731e190b360dc85c105ce178c3ae875b28c2168c1668ecf006e1cbc74880611e12230c88442cd8a0a0d643ac835f0a161cbc18782cd0c36290c5078701147227863a384cc859b3aac1b183590c2e186c16682831ea609bc4f042e785ce178c0808d93223a1cbc6d1511d9b0e461c6bc50b380c647ba701c15d1e5537a601880331b5122060ae8ef48bc704041158eb31d12178c2f388808bc73a242f18881a4e23b122f1c6b5059b1d743ac82cd0d290b9e08085f5045509ae01885a70cf1099e86a8f6483db0b9c1768e4083d73a247208eb310ca3b22080c21f02023be4080821f04ce08449128e9c8203099c86a882d043604040f581ed1f86391a0f6c5d924a23f0c75941eb8422040413390d51c7e456c748806d22050406108915b04ce20b408081eb220a07b48e7826504d643544169167239e0b7c0f68265220a143c3ad850509fa1d6428585e30e4a17b44498e028bc712cc1fe88931be909ae16f821b04d6224c6f6426b84ce20b42f188931c1107ae080821104ce43548818e90820309ac00082110436099c080888520ce20b4440806f223a37a40f5826f1e0217b4a308ecf08d6432c1708433248642cc77e8dc104ae45420f5c1eb05be224a6f4c3630eb60d643ac8265050607ac2f682df28c21c9476784c91dea22748b28e1d0ffe3c12440c211043609ac10f82670202221483390d506c60d64440828300e6012404485ed28c23a3474880691bd200043ae875b0eb206e423593bf05c2132492187251b1a3a8401585c70e25220674880691bd246d4440426b8422086c13390d5105a09ac88e8e9100d237a288ed10500de37d2135d11d04d60994a31806f03d60b9c784546386be0d641878e910326050c8dac4b321ad09ae1af835904d54476759806f1d110b8674a806f1ddd09ae187889284cf220c10d8211043e040475e8e9d1df2461c10f82110436220c0808e9d10623be4081821f1e7e3be41088e9d1abe086c75e875d0eb61d640dc826504de09b413582671e6e37f42f6869508d646d485e8f111c9a0b7c17087250f46132479094611db6104c88e85a30b8e172c79983db1e7544763a88759143a290c1dd911ca8c31d743ad81b9079e17342d143db8b5e129421d83da87df45bc90f8f4682030d8c1ac946302020fbc132828128c23a4474685ab1b4e11ac74a546182063e04767545f8e7a3bd21f7d15b07de3acc7448eaf0b56369c75b846b216237b28adc5d70bb23a421f7c75d0eb245bc1f785ed0d2a1a5c876829b1dbd0fbe1f7915b1f023baa8adc2e728a216ac85e8ece87df3a44a2a8e8c820301243ae875b03720f3c2e685a30ba217b41f7916f1d4217f408086ab1d290fbe1f7915b22de17f4355945f238e3bf40808eeea8bf01940808f1ca2b73b2499985a70bfa1aaca3043efa8ca01bc1f78eb91d92456c6d08ec687df45bc90f83ef28be3cbc35588b687df101c8ad83ef1e8e3d5422688b70d563c6aa32cef5243e456c7825463a8c642b478054638bae42b4752916f1e863e04771810124363c62a30cec102023adaa2fcf2502023c32a2ed45d1bea37a44df8e04a8bb435441691051d4a40bc748545b8b5616a4773408b80ea085404540d180de0342033c06704da0342a2cc47f0c763162a2bd45716ee190c5ac54578c7e18f45ad54558b5644e2a29c5e70bde089aa28c5d90bf5513e21d85b1220600041ef544d8bce1ad430e47b585761ed2068c5d901a14d8e1ad9362a89726f485d92d2a89319cc6df544786f218f462c46898eb21a221fbc53d0a360fdaa22c7e3203a213408d8fb6a887041c8e490612879510609190bf063a4a526cec40d1b394a7e165929e87bb1a8c1ee407d832601f2214c42908bd50fe0308080a20317948804891888200f4448543d89b621d2101c53b040550ee091839d27f550e62968188a33747248cd818e915b0a7c456542f8a760dbc1cc855f10d621b443b88c1203a1f049508769077a1bd436c83190e9d21e615392df10f150ae3768448a83f147428b8a9ea8271a342a88470a8231814209538189ca069a95ccd7f0dbe4ae29b3c3a3282d4c9e1949366a2670c9c8994efb86663bea837c3b320dd120e0348482a63b0dcc98e4fbf81ba4c9a156c2ad27010d863458fbe869f0d840018635069e097a402c3a5100935ce2998d728c1b4c8c306530b8a864c2a857c607215d316628d8c5885b70e1c75d8f3905b546be1b691aea6fb05c49be53e987264fa2a06c71509990b4629d82d10ab94f8696182d2a7b30de43b4535786ee05ea98fc53b0a7a2f4a779c36f1de546be907817aa20f141423950db8a7614f4562509da0964afa7dcc39710193b3603d912e9d171f8c27f80a9070a097c1ad8c809cc70e5c86d4e2ba57e2b9a57fc5050a1e11da3f5c54b099d1ebe8d982d28a0314049ec467b8fd6157a02cc0590c67155c84e457f874a36fa1f6c4e115a9) (q (ReplayFast.packedGroup 6 0x2b4777826704263be43ae875b0eae1a5c35386a11dfa3c042e38663269a1ffe24289088f6b17f44429067109e09ac0a88e0b245236b239cc5ff015a3b3a2ffc1fd061202b4133820f1d663bbc8bd888083fb0c2413380ad03fa083c75981511c8e055c3ff8e1c8aeb3af47578ec71c2a1a9475a444d9e763b6c79f8e290d8e1ed20fec1fd0c6a113418480ad04ce083c1098eb31df20fbc442906702a2391c0ae81571dea38742ba8ecf006e490a2bac50f09fa226496891831cf107f618480ad04ce083c1b1850f0aea0f3c02b946103f607f475981511c8e055c70e80cd01e241d48c190a12292502a2bac575089a0c24133820f0bfe171c0ea81d31d823b7c7a383ef110a419c42781511c5a449c72845ff8aea113418480ad0eba1d5c7828ecf0d56487c01b9137110a370483390cb086642c477e444d815a099c1098ef904ce084c10780ad06121744a308101037211342ff8ecf08fa1d743ad85d50ba61ce42e385a3082e3c043588a3e8e733b040328f470bfa2214833919702a23c942278e508bff1aac2bac0ad04ce084c77c444d8d523b3c2ba8037087617fa184c0ad0202361a163c36306b2448c14340ad84ce084c08080ad1b26175c1848d8f089a220c86a82c71b0251842f88da30dff12d486b42c78e72099c08080ad0612363c1098d930bae113444190d524c235c403d81b907aa0b1c90884191ada014c37f85c70b96365c6cf84a510ca349a37fc101015a099c1098d930bae0c246c792111ada014c1638d8b07aa10642d58739089a220c86a92611ae201ec442906707921d743ad8759037220fc6cb8865147e34dc51e90f90b46366c0fd85f10c4233ac37f8da290cb363c6c985d7089a220c86a92611ae248446b680f11b160f5420c85ab0eae1d6435c8d9b205e22446b48d65013a00b45208a430f461e8450e8a3b1087146ca17483f8d7e1d743ab93030cc6095c2198d65007a432a39cc101015a099c1098d93089a220c86a85d70eba1d5c34b86a71b2e171c33188950866360482b8f64889b44e4a2a85fd0b4a22546c0430984ce084c08080ad1b26175c18488411112487c1ffc73d1b3d0c260dc875b0eba0ffc0808267015a084c6c983091b0211346b885ab0e7220fc2d1802b1eca01a46c68d68907f07dc0fd85ef1b3640bc03e8d688e7312cc7e4444f89920b32226c267042604040568d9300da3d921ffc267042604040568d93061236042eb85850b8e172c0ea81d31b3e0fbc4429067109e35b4507806d224e35c2163c267042604040568d930b56175c3558da7226e22144418d6520ce4354a2782c70b8e365a163c5d70eba1d5c7b2944f0002365c8658257058d0c26133875d0a1e1d6c28283cf0b9a43e48bd8470815b099c10980ad041e3af4031875d0eb60c241e785cd21f23cdc1ff883f108621243e68081006237342f192db1e222264219848087ff0c24a3085d123610c261338213015a018c76d803701021f1486a830900c6440c2f083f58e623cfa184c063015a099c1098edb006e02043e290d50f8e419c790919706123cec3938f3e858f10cc33540ad84ce1d743ad85d7058e0f3c2e690f921661d743ab916f0bfa1a5c35590ad1e3202b47a142c780c6099c10782c71d5e515401b887c858f018c92982c71dce055c0a88e190ffe390a166c75b0eb217c41858724858f175c031892284cf0404166886504ce35e41638e8d1d2209fc74c83f50e723aaa1fac27f1d321d147548da1110a220c83390d5109e218c7098e3f05ff014c8df42c784ce3a4402b810104ce35e41668865043a018c16382ff08363a5435591b885ff099c1668865020235e41638e9928c217441b1835907ea00c40198db51c26113c0d88ea90b5247cc44190d505fa0c2493084b31d5638fc2f682ff050601f4a2e43f584ce0b3443281011af20b1c74c806328c227540408eab22a617b444490ad1d490b1e2e682c71d2a0ffc1fa89031b6a4f8c75042c78e8a3aa42d4806328c2015c9048da71d4a220c44485ed21aa454c7558863010238fc01991bf1c25099e163810110ca11344418d8700de099a507c10128c2494c6c048958eba1d5c34b86ab0d4e362c0568d96889b0b1c08088951b02173443285d90eba1d5c8b785fd1b2e1a5c3558663089a362a44ac101058e2194a2a8d86858f2194163889500c2458244ac2c7105a220c43282cd112a283c7a74895a8a2225484a511da54a3bba858c2570cd542562d48f04858f0b345078865058e3d3c84a82c711064894767509590ca0b1c7a7888922a600dca1f4f4fa8b65142507c75b0eae0b2c9e348958b9a1d6c3ab82cb0de50b1e03088650bb20b348b38a0f112a3c6435582c705960b247a78e310b5200cc651c5f923d650fa163c06122ce441470285d9239e3c0497292d51baa0b1c7a18ca31106435488081271caa01dc03082c7013a3d0c84b8ca301e2222471891530066020244aca0f10ca4414a3085d900c2473c16685ed2162467c96a8895223a42546d0914522e60b1c90d8dc4a2e7486c78a51458b9a1d743ab82cb03963d1c6ec84570cd544764328061141e47bc858489580c24b5416f8e091e3a37743558081006638dc16482c700ca328c44190d5220212cc09388951cb942c6a3085ed220a37d47848eef228a1aac72392e500ee018496a80811b8200cc04e91731c39) (ReplayFast.packedGroup 6 0x3cdc35f8f330b6209ac3ba86210ada3af46af847d0ea21d5c3ac848d133201b42f083c90dee160c42091b080db30e461a851b0ab221b442a89990c4216c42f083c905fa20f4833887b00da4694364815709610ffe75e86f50a0a0d641af850b1c9a135c18884bf05d2308a135c75904d5001e18a800b0d2e178405690ed1106435443180071c8205248d88d7c800f02b43ac800704d7123461d40078bc21a5c876888520ce220c86a88630b561f3c1358775089a11f41e486bf0ada001c1ff444d815a052450743ffa1da22142d580ad0ea21d5c3ac8d5b1b2e01b41ff40078bc21a5c00390ec84d702b435f86b91e8639540a48d9b04d6055c6ea91831c610c564408edb1dae357400585e108fa0f2405687510eae1d6435f86b90ada3b7c77185a722de221444190d510c6390c0a48d8105fa12f4036873d1dcd01b631086c710f606d40db89b7134e26c43bb876280171784056800b062a01b476b8ee30e7a1d2ca2d844d124501b603687618eae1d641e185730f5101b618a8761001611f405681fd00da22a42b687590eae30dc61d8c39186a146c29d8dbf067228763538c5880db16ac76287cf00da3a92507c5df1c7d0c563b086f5110202b4282835906be142c76d8f210e963af418a81491c9a135c1888ce6862b178418a49ab861e43423b0c5e111021d8420689ab062a3b6a4d5c761081a1cf400585e1015a516c4d5806d1dc6113683c85fb11064354226406d815a283c83c806c941f50d46cd49ab8ec21cf4a2d874b0016248c4d58ec50f9e3a924d5c46b00db01b492949239d1a1f3c75747618ec22204790875d0eae1a9c24293971e4922a62d580ad1d72515444190d50f9e3a6483c844c8f9f01bc45447618016178437a8881015a1d743ad85050eb2142c3b087cf1dae133479484190b5623442fb874f135e315462588830b961c0441690f920463a62468c0491dae16ac2f080911e5617dc442888320ce435442788631c4a46fc72447cf815a002c3e6c7570eb215b43d484e70eae1d6462a8c5318a2312c623852128860b445c983a5033a2f423b0c5e11db63c842068315a57a364a036c0ad00c601b418a444d815a218c7b28063062b01a46fc8d691bc20526024840d0629023602992b6801702342268ed70b56002c2c285e1015a1d74287850509fa1d5c28581490d6e198c4348433007a4b348614149889a0234792814911061a6476b85ab0a0a1bd428584cd08fa02b42b987ce889b023400585850eae1d642b6873d0f52516c22687610f991f3e2f083c90ea21d5c3ac8c5518a631444d58c4b0eea146c2ac84bb0dee21ac3d686210c4a358440a47cd815a1d5c89c888321aa218c8178c5318a230dc28d930d09ce2f446258c47033a510c5c947618d321f3a226c0ad0eba1d5c22686628bbf0124206918c889b1a842428c36811b1bd43378881001617cc2c280ad0eba1d5c76d8f210e7a1d2c79d8ebd0b6a113402981e303ca23443ba87610d6e198c6e68433007a4b5c1ef8dfd107201e43e6808d0bbe364a3b0cf210e7a3cec3a587570ada11f4056836306a23ccc12f869d02fe314c6288b930ec21564745886c91a302b43ac8ade8017002c0dc875b0eba168c05688e2811b1034046400b8b8e002c34e87cf91021a84799400b9102172c2e385a50bc202b40058f331dbe3d1c2fb88851106419c86a884f10c640bc7168e511c0203c403b8d8d24ee12cc17e8d9680172344056800b09ce30da005c6210b96162c2d288d10bc21bd4440847d079202b43a887570372002c6af8f3b0d8e248c3ba87770ada1d2c75e844d00a6283c41e887b036a06dc5408a790ec71d843b187cf0ab1283e37a835906be218c8178e4d1bfa01dc078912f028a3a3c104830e92471d6462a400b8c4217841e487590bee220c86a800b0f5a1b1c49186f718a9248e69782fd081a367a005c5e10bee220c86a800b1ec923462f086f511020f2405685050a163c8476b84cd0b5623442e385cb1e4a3cac34c86210d8e17dc442888310f643540d988631d321d3c8018e4891a316ac056875d0a1e1d6c28284fd0eae1d6428581b90b46234479286b70cc621a4219803d0d42492a468c6990c4223445428a6f0dee4192440c7390b8202b43ae875b0372181443ec8e30b4520fe3ac8b510ce62d323dacc3b186e19cc60c4739815a2b422ffc26f18310c2630285a2858f1d743ab86bd0cc506662f3819884cf02b428784fd08b61adc22c41fd815a023a0efc50523090756056836306a2077c0f285c704bd040676b873d28b502b60568267041e084c18487391d663be441f81010b8e172c0ea81d31dfa3c143da85fd110a419c42791271c39040641f873904ce084c0568ef90b5607f4777820f1d660c2401b85ff020221f444081d11246283c7809157110a22248339153219602040a8843300b6017472382c71bea064c8924a0f8eba1d6c87c86b91251248e77e875d0a1e1d6c27e8dc108c2224412684411e02273c87c4881820221f40568efd0e72099c1098ef90b561d743ad81b903ce4f2c02785ef1b822244780487d84ce02b41078eb306120d8c1a8825f02a2055c7238865a3063872080c267042602b477c820f1d660c2439c803702021d743ab8865110a419c86581510866055c723866b1c3a0bd40e6912690cb20fc0568267042617f477c483f83fa))) (q (ReplayFast.packedGroup 6 0x78c12091c31b963cda048c00b000e099c3ae875701223c542e386630d2e1aec78885d72232129c25581139e1a040639e8f1a8123002c0038267015a1d743ad81b90122044c2e581fd0822129c61889a3020110463ae875b0eae3c9479086630c0218541ffc99b0b4507f6056850f0a0a13f428585d7242249b479286b710d1044e0058091000e02b408985f5082630c425384ab1e55044e0058091000e099c0568411022612ac61889a3082a104c22681fc8123002c0038267015a1cf41ff8411022616d42558c311346113479981fd01211136056875d0eb61d5c0dc86b70b8e37342d186030cc5104607f80ad06a213f4054843d031230f40838b8e87ff175c1ff86ab226d0ffe005873d015a044c2558ad483df43e48f641298bae1a948764113815a3d1c35b8dd8812302b408986b71b2e018c01b89c12349002e048800704ce002c0948d8b00c600dc0f78dc507fe4d3c78843ff815a4a3c78d875d0eb606e42e083f51e2a11041f782dc87eb17043ae87570d76198a1f7c99f061107be056928f000e3c6c2da82670d6e3c540f782dd05ff1d1c20a42dd986212943a38f0c83df0f243ab8f11082e175c3538c31133230e461785f90db618e4809412980160244003826702523c54056928f1e361d5c0f78f0d094a30c46248c3d082618ec30a8c4683df04a4056928f00a607bc16e8f1083df3c5478d85b50bae0fbc442906703de3714043801b236507be01e8678825302b49478f1b0b6a1d743ab85c70cc61aec78881290d623c62094c0ad137e3a5403a9276801702b4048928f000e099c3ae8757025210ec21e800b0b8207bc0fe82fd8cc61abc8f641fd8b8202b43ae875b03723d1c0fe85a30bd6179c750824fa4e23d0a0fec99b134610442528f2483df02b42e0875d0eb606e408986b71b2e00dc5df8f430bce21f2089c5c10eba1d5c6b28dd1006e198c3578bbf1ba9002e21e843b0016044c0fe81ef1b9a50d46b241ef815a1adc7608d9702a2460c7284113815a014c003841703de4d4c08941ef887a02b4029808700b605fc9298dcc801702b494780070eae023416485c71e8e09ac0058416825302440038267015a267c61780530eba1d6c0dc8093082e170418440938a1e141408880868123001c13380ad1c4204a46178093187a1d2c7128415094a024471a4129815a10ec21e8e2d0d6e36a2049c00704ce388409480931c4a1cf400380ad0eba1d6c1a8875706be06e471a82d704d6079400c8049009e168c6b684171b524ab42f38e30825302b41a8875706be171c2e592871c5a38d421d8c3d18821b7c60f4093800e02b41a8875706be06e426c80930b9617049438e35082609aa049c4d90eba1d6c282850b0126133471b84b5134a30cc080d4110b45024e08084b70126382c2f28f951c25040626c875d0eb614142858101099e3e547098129220238a442088891f0104a63ae875b0bd2168c4d18729094a38d2080c9a51866168c2f4841281271d6c3ac84b3096e382c7ca8e1300de440c85e884105be22243928f810bd238a2036c6151c71001e05680070252175c036928f0126430c908888321aa498470581011c6e3e547e18e128203175c37f409380da001c056928f1c32024c0a78e42812701b400380ad251e386404981591b0101b609485d7000e2204a2d81ef0bf6220c86a92611c8601b4080824f1b0101b626c80ad00da30c20f7c129000e09fc2eb81ef094a367c08090c31cb2220c86a926083df04a42eb800d24a504a600384d9110202b4282850b1db604a479d84a51862106408084cf1c9a12dc622412991023b6c00384d9015a1d6c3ab85cb251e38a437984a7059630c420c80491d7a48f40aa8e4c82030124056923c800f02b400382fd02020bfc1fa8ed71d723cbc2d485d7243e22144419067105a435442783ff1c4a363c0948e991f2a4a14724412980de48bc0f791011c920b7c259812887eb0fd420682ff000e1cc477594351b450fd617f800708fa02b43ab87590ada30e461d8c350a3614ec2ac886b10da230480e92a10efa1de461483390ed61a643d18c3685ff001c44083f51e41052605692808203001c44081011e423cec3958f3e820305242d5810082930bf400380ad2272220c41690d505fe1cf476383ff1b3e052472c88610bbe3aa21ffc5d723610c5686a875d0eb6266c2d185f11f863a3217fcf2f0e4e3caa17ec74b000e1ccc797426b987230c436f8c1c8017012416493a8800f22040058697000e09ac17e8f2111a2106217ec74b000d09ae003800b0d2e178444080ad04d61d1417f8edb28b617dc44190d510c6390c0a482fd1b010bfe3a285e1015a0c540a483ff0b562d1c17f844d1b3e1d8c44190d509791d8e34b85f8897b178417e444d8b561a5c2f084ab0bee220c86a8d6d05fb0bf425992c087ff220418a87451e762d1c25582ff1c510c5628286f50a16135c960426b8dea02b4282850b099a09ac72484bf186509ae76b800b0d2e22047908007015a141437a850b099a17843ac90ed187630cc4418701105a408c61082fb1d31001e00586970bc21bd444083c9015a14142858315000e3c8426685ab0bee220c86a88631c9209ac79086970bee22143ac8999187630cc37b887b0d7e1ae479286211e5109ae056806d81261062003c00b0d72001c44080ad00160c541ff81491b26) (q (ReplayFast.packedGroup 6 0x99e003847d022651820cccdcd1b6a37742368db88293052403f847d000e51840cc826684f712d462541998bce0662133c41b0e7105260a486a5015a099c56d4149815a001c1339461033217b42f78739080a05243ac8ef91d3a3cfc3548c5518961c0485e42678ae2001c31a80ad1af60d8c44c8df3281d066623e91ec8293001c96880ad000e35ec44c850f09fa18d423e845f0172518402b83cf0a0a142c0dc814923da17b426b931b00ee1a440734149800e22642718405015a35ec28784fd0c6a11f422f80c10172518402b83cf0a0a142c0dc8149033217b426b931b034d066628283590be613240cd81a68293001ca3085cd079e02b43ae83630eb614141ac850b21f217c414384d700f6425c09a8204825717643558ca2807b09bc17e4007829201fc01e847d04ce001c0568ecf0256105c0cc8efd0d6e370421e8c2e8333001c767812b007a11f40a4807f082e099c056843b185d04ae0a480071d9e00dc03f803d08fa099c3ae875b037217040cc8efd0b6210ec1ef8835111e04ac12081b31e02179c2d182ff146906ce34d91c28257001c767803d03323bf421d8149006e16c41ef8831105a17041e380ad0eba1d6c0dc8f4b07f600642d185e90bd604ac7848e911e0a44241658eb2833300f423e826707e9052600380ad1b0e0124043803d08fa04462878505022104061ed9067110a48da01ec10105ba001c77c8749007904ae2e885e70bd217ac7808f091d22188436381b30f5900f6003812b0c0a001c09585c1007a02b43ae875b0eae06e42d189b50d8226bc31d8485133d04ae2e080ad0eba1d6c0dc83ff1d660d641af85e90bd63c244d58e908203001c767810105ba04ac01e86a7000e02b46c38f0102923bd42fe888520ce227470e928f1e0a129435c8c468257040416e812b000e3c0403f85f5015a066420c86b9186d066678086b9015a30dc26c87cc82571a9c01e410185ba00f433785a7000e3b3c4488dc122ae221444190670202361c09580ad253e3c144278e1d059248a2095ceb302a2391c0958f05109e2192095c0ad251e387444e945e8203001c767803d0b4e02b40808d9d1dea04ac44e928f1c3904ae7678f05109e477470e410180e201d4a2e403d800e3b3c77e80ad0d6e370401e81991df204ac7809157110a419c86584330d7e0402095c0ad0256361c13d82410d6e370401e81991df216ac35981010866432c41a90670fa622149a38df520f25144748412b815a1adc6e0803d03323be42e3875b0256455c78086b302020b1c2198e91219643c4a1f42c7a69a12144cd412b8b5602b435b8dc1007a221444490670fa2454c09591f901020904004805f0162391c0ba8107259238720ccc0ad0d6e37042e3875d0eae0b1c35e8433260609040cc8d8706123a442428fbc86130184a1f87c70f8a1f44416934722ce37d42358f00833302b41b183590eb201242078db703323c0414187b485fb018490641d5a2ca4154861412b815a4b140ea802f02550b760038eee83ab1d743ab90a6825301d404341018eba1d5c9cb400b8a1e441a003c00704ce02b40058ed30252386494781011db6175ca2d81d51b7a1adc76f86a50bf2220c86a82dd22b237c216ec0691ec907560548101015a002c0948e19251e014c00381d505920b74120824d258a3b7a080c00b000e099c3ae87570b82040417e8ede85bb3b4c1b183511db6516c35582dd186e47b460986b104bd0b7676d8413082e1cc4775892300ea4772094c0070016099c3ae875702523b7c2e3866303fb1ac48f64129800e002c7698267015a1d743ad87570eb206e431a81011db6175c2d386a50bf2220c094899b187230bc61b864318261b0c16e831521f23bac0fe8e8c85bb02b43ab85cb03b209ac77341298016040476d85a70bae001c76986a50bf2220c41680ff0eb61d642098417025216142e582dd1dd60c24746902309ce4242184c0ff2446113c2ba814d1c850b7600581011db6169c2eb80071da61a942fc888304ce02b428785050eae1d640fe91ed0e6a3a32094c101000e105c024841300163b6c2d385d71da61a942fc888321aa099c05683510eae1d641af81e502523bac4318e4323da07f474685ef20064f6a0fed0d5105a0f240d9902322021bec38087ad18ae18e46214129800e040439884128203001c05681b90b8204043ae875b1336168c089c5e723d904062e0800700163b4c056875d0eb606e435480918c2a26bc184400b800e099c056875d0eb606e404881010b82002c21d83ef185d002e08085c10122002c0038267015a06e408987410e863c340ad8eb682271d743ad87571e360b7425583ef1892268c31d85a30c06311a080c091001601040038267015a1d5c08085cb0226175c0948f1b0956312461e863b223104a692190550251044e7888f3b087612ac61e4101812216c40058041000e099c1e480ad0eba1d6c3ab87590372044c0808f11087631044cf899d18860f7c61f86370b4620c434d85d1105a3cdc3d690f90bda3a7479f86f9204504060898091000e099c056810108761a9461f41018bae044c048800b000e02b43538c372232104c2558100822702442d8800b0082001c34b81fd0bae17e488c8885094e12ac8339243022507f634b80910b62002c020800704ce02b43ad81b91e2210ec617899f07be105c41a8049111e) (ReplayFast.packedGroup 6 0x18de15183b12499188e3ab816d0a6640d2301c61f1b2117f681d81788bf30a8c19182d68bef0dbc80f45f385460c8c2f4c3a70619179619981cb05b1178683084ec8bbf044c0838a688b9b0e8c16845a78732505a2bac86d203a35fa16ec5370a7614f429c82dc8acf0ec48994565a16e156225ec3d1079e4bfa0f2c21f03c912ee46e92ef126512a6089895a8593242424583cf082a0b2425444ab94aa4afc4ed44a9879e2424253c48b0825128e0038e7b1e663d0c96c8dd088db2904089894a889b1134527864313ad113631d863d139d10e614f92ba88231514267440591ae0ffe089892e87f70ea487140d58fb603521fad201095d0fbe45086e087bf048c093897887bb0f4c89f42fd8aa20bf21edc53d073a19ea1a3c3d328190c563108ebe85cf159428942c7a296200a0f7c1ef23910a7684e8d6a836f008400c8088836b06d40db8346833321b43f18c5c8227066449085710ad60b1c14e891502260b9c18a854720690c562b98f0a86130df4151832319010bf61e9890485e30a7c1784199858e0a74294819909da157c08985370a7214ec26c83d314b62414535419985fa066448483cf10da1f8c80e84ff100602a431a8e0c85fb0b1c17e886d0fc6407427f844110050bf614e852909da157c26c853b0a7214dc1e9891b099a1c3449942dd87a625e4482898683330a7429481990abe14dc18a4199858e21b40cc8a46858f0a7448482c70612123449082dd05f90c561e984ed0abe136429c853b1492241452a42dd85ba24a2184c29d058e24241bd8529079e0f4c7ee831506123f7c209872f1fce12d489f8a6c862b0a741e78fdd1da23b4c16389090a5205d40b3875f0ea60c542af886b10da406446087e3203a472427f8fb7100602a431a845d0a6a40d42a8854b07b6154c1ee88150872025c31187dd12e2295441e8ccf205e4bba1eec495097625dc6588a6a87b7292452d84390946205218ac3d30a6e14f429c853b062a25e44c384e712090c561e8847303260c542738a770f2206ba18ad32512350bf6242890e85bb0dec29494591bbe18ec2798442858f15cc1e78ed31da20b1a14ec90906f614a416e82fd053a0c2626c84e709d229b452f849523fa041c17fc7e510ae12ba14ec2dd09b214a414e827b05fd0a7616e84d90a520a7417fc86d09ce0a6214ec47d079e1f8c80e829c85fb245448482dd09b214a40cc886d05fa139c49082998532157217ec4e905b90b861cc83bc85bb11f4165c3cf08261054164c0210032186c04342c78ace15ac81a429d89fe200c054863508ba317452342998a72246a13dc37b04cf1f8c80e906909fd093e30c808683df412c40141998fc640748e484ab1f6d052636c80ff1db1044e25284a71db1034e313862b050d02c62c2858f0ccd02b603180350fed02562d685f8811b02546d740658f86265a02bc3790c7a146c3b540318c4e401c3314009808647e2003c50b0a0a1d6c3ae80ad000e0f3c6bd85cd28c2002403280571e1a00c475b92d111322204788808d21f217c47778f191daa3c7426686a104f5023674a8eef05c2471c4578f1d0bda3c62018c0650012015c78680ad000e40ac15894610b9a35ec165808d1e36388444c84a911023c442d480311e321a849378c46806317bc2f68eef05c200c478e40938e22133202bc00700ae17348494091a4c23902032c00722f6024400480651e210246003840525a10196004873d1e3616a4004800728c217442e68eef116a362c031916a80c30dec81e8802807b3bf425a80648013024c00440339e023d4c25a8f2880631b1c8bf91110dc5002600385cd015a0244004808d0062018400394610ba23be470e85e70bd600cc780803d1d21018601880ad000e1734004808d20560b2c048847d28c217446bd8241079e1d743ad8f051c3a16a401986ab02564474748888721f220447808299265a052c1328df51c8e0bec97940318122361a004c0911b0e02440a480ad000e35ec12094610b9a0f3c3ae875b00c217ac87c8efd1df23acc78086ab0d6e3704856927300622214443888904e21f4440891531bea0a740408151077205740048e471dea02c42b8819302ea06a2030c091015a001c6bd824128c2034c77c8e910bce01841ee8f0081a702440a4800728c217440568efd0d6e37047598e9100621aac17e8061116e09bc78485ed1e01024623e875d000e0f3c3ad85cd03de001ca3085cd0122034c44a86a31b26179c6cd40d38122052405686ab0d46044c7a18ea50d6e034c1644113800e518405685e71e663a7435b80d31b9902460039461049e044c0a485d1015a02442f385ed1e661adc0cc910a81230b1c0a480070b9a02b46bd875d0eb606e49388f431e6e02444458659186d044e23e81131b25093e133824f1af249c46cd424f829202b403182c725ca020401882c90d6e093a164d2711ba90b1e0a480ad1d423a9435b92ad1b69099e2fa8149000e518405685ed04ce018c1638ea10d6e066497342c7800e018ca3085ed02920b1c031919f287d0b1e2fa80070b9a02b401981990d6e019471688b7011a3b020ccc0070b9a02b40188de9011a0662133c00728c217b4056902b1af2368c03788b71afa0b2c6cf92271b41052623e800728c2174428785050292099c0498d930d4a169c6c384710bde3f146bc409388fa001c05680570125)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c3ce866a862b0f3c20a8413059224840108019049e1f7201ec06d23da1d5c3ac82c9062a248401e80cd88fa12144e48a41019a290a01ec757062a16642c58665007a01b437f844d09450c5624684890eae29044e4803d0b32162c33586ff146a190c39441b7921e24bc32188e88083001c7398e69094a3a0a01ec7570b32162c18a8665036e010428283d30e5e186c2668485089a3c9401e89a4862b12340dbc47d0eae1d644e48a4114861b041648921019b14eca238a3e80831d1c06685350eae16642c5804109121992020c0cd086614d40db8433000e01b41e780411dc639a476d86990496275c24789c88083001c036831500823c0473686990ba611b218ac5b1000e3cdc73b869d1b12092c18a40418042175c2d886a708da492c0038037008235d49d38e0e836f001c03683cf1dfa3d0c73d8edf1e661a842ee846c819b14d437d85990eae162c33586ff0e821b041e180cd081a06da066c0070eae08b406647418d821ca603684a28dff006401380c68df716643ab858b0cd6001c1e7844d1dfa39ec76f87470e961cf47998ec11e8e177e15c8daa8aff1ee43b54569800e092c002453580da47b2165c363059501b603684bb92420b262b882c887ff148424a8109257103364cf89b50c86262a036c66f0a6a03341ff890f0d0a23b41d1851909760b4403689088a6b03343c68932897b11f42af44bb8d720332254c39f1b7d0ffe06683d1079e0ffc25d86b1280d0ffe06683ff0d7212f21ffc3ff019a1e3433784a90a7614d428e8dbf0abe0ce443687e30bbe05e229ac0cd0f1a12a41ff866f12ae146c6df83990f46252225dc489019911b62d5804324950ffe06683d1079e11f425e83ff280e1012036c4d900d90ffe1ff80cd0cb218d423e84bd0f1a24cc497846d118a407428d876b06f223a2236c53b019a19bc977877f07461a144b043ff88fa033425e86350cb20ffc236819d0a6a24bc28d84bb0ed514d623e80cd097a18d432c83ff08da06743c688b3118214d44ed8a2f051a3d044f44535819a19bc29d877f07320e8c34289dc89770dbc1bc89c488db03343c6866f12b6255c49c853b0a360de4342876b127622cc1d190e687ff033423e84bd07fd11362268a8313b218fc52844679316267c42889b4830708d42cc858b06fe097c3c58662819b033441e8182819b060c066856f0f8a15a437d41838cde03342cc85930d2a060c418893311ba0e9425d88c90fe2203448484e712350b2e003825a830b0e941684183819a15bc2bf892108ce11f406684d903061244394846d09da14bc435903502de14d20c1c57f0b32164c2338695019a19bc2428185090a248423e84d90b32162c276886b10da230480e82cb0cc61bfc0b6819d070240d4432818320851bfe25483ff0a761dfc4a9894d12ae0ce46ef42cb89b22484276886b1182188c499853b0efe0ce448a84d9124213b443687e323fa235a0c2c57f1242119c23e85930b321a5406684d90cde13b4435886d118240740c28623035d061649082cb08fa16642c58663035e22040b690350306061482184ab089a14ec3bf83390ed515fe23380cd0cde1d5c3d489210e8e0f0c3ab857f09222184236457f8eae001c23e840d090a08b42bf83ff126d15fe3ab85990b16198c43e453587a2290c985896c85971f443ab8738819b0b24066857f035d05ee1bb824d02f5033606687ff05950336066891487bb0b24490853b14d50336164892105321e6c2c985990d2a0ea416584670afe0b2449086ff08fa19bc2c5802b004200643318535095214ec2af886b10da23043f1901d0ef21bd41ee87f902de0afc81a80cd028a0d7c1a88863264e0cac98987c71afe1d023fcc2c9124211f43fc44a989522a2a2bfc2cb08fa0b24490866f0b32164c2c5816d109e1a54233862310c2198c39c8887206a060c0c28895033a15fc27084ed208621922bfca6b0afe25da44ac2cb109e119c16486230f51221e16489210596213c23386230cde1664430858b0cc611f443e87a8910328ac9fe8a8a90fb1ce40ce886310ca157c29d853d130d2196435886d118240744af92ef09562a2a431c00706c60d4412d48618c4611f42428729147e2904521835106c6001c29d94471392030412c484f859220f614c8920906f0f441e785310182116a165c2cb121120c61e8855301ca11ca408c5990b160f441e7934108b6117429786648ff31bfc6df83a511b91f76408892885331e4414c47cd833a101214cc29912010bf60ab8f8685331f743e787590aaa4fdc39486fb0f0e0bf428a87f9053221b480e890f125e1f346ef481188fe243a3fbc36f1bbd0bf617e84e712111f763c689288ab714742ad47db9f72406c9a147d3865a4bf21efc3df142a04944b547d18a2a1bfc0b690348f9f1e4492347cd86de1e1c49747c792ae4d6450247c58aa200841e8802721ba11c23dacb4d08fe2d123bbc4df024a4fea3bad0bb07791d8ea00886c8df705bc37d474587724fda3a1c7e323f91d064fa89c31ad6250239cc51b0a32294239ac1092881156e2ad872ba0c24c72394c16d0a6240d237fc51d0a32253237dc759242912f629784bc8dc31d6441b46bd9f72049494a46b386420ef2352c11703111a6e37a92a88c8f195c3404347805600841e984e7068e191a33dc38f031117e61be85f88cf31bb431cc38905ad) (ReplayFast.packedGroup 6 0x174c8ab846d110a222421990672116454c00480b303920204120810900be19ac2e180190376143c2828477013a047c71a8e59009a01aa08fc757079e2d3a068c007044e2b42033c6ab000e39a42d680d1049236f408f8e8d00ce360401a812a80cf3a340038e690b5a011403392171be1047e0038e6901a209246de811f080a360208fc0071cd21aac7388ece81a3001c73486ab01a2360401a885321161b2a068c36306a2001c13782591cd216b435580d11dc61014746811f1d9d1016022808a81a30d8c1a8800704b20114358840501160342202c0450a0a1d5c3ac8031242e19b2068ce8d000e39a42d6826501a23b3a137c6ab080a36041b18359190a304c35882151dc63a34141826f18b510160038e69006a321442986b121163b8c44285d3012904063a480070202101439f85ce880b006476d80071cd23b7c12585b31da61aac27e850f08b20d8c1a8825b0eba1d6c63f8c85138e304c21f86c30b46514c6de90f922a23a340338df0820313f428784590e92001c20285b10e7e173c220843b0d4e0404002856900864cf2080c43b000e10f474181010e9639ca21dc00706c60d4412d8e771e22092c21d8c7e8883006427e850f08b2001c1b1835104b61d743ad85d10b46110473b8f11049610ec4e644418376176474a843b146510f635385b10086092c99e44058e7e006479980070eba1d6c2e78f47080a17442ec85a303763a82202c0071cf6010c0ea874b1e490f7e1268db087bb304c1ee824b0bfe3a821eec0071cc201041378cae8067001c1b1835104b6142c28284cd0066320c1e9c0071cfe092c7a143d18e96133a1e7c04320ce422c00486df03910f1619087da82ef041c0bb434d8032097c12d809d20e10d1e00c83ad046a0a8c3ea8ee902e60d3c9a2802d23564d9217cc35b069a0b4a0dbd41d036d0b7600c85c72699003e00c800f01550b2601b90ab01010a6614c82c91ee610ec7b842c9887e11047ef42999ff23de421e8fe8836f344c26e8d1880db0a8c7a6401989760064270891480330064480806d053224ca0c1c6f50e5901b62ab806d078a0e644668183125e146c1b789bd05a2505c43688770dea176c80e87c120121dac2fb83bd0db21b1c31a869d0c4216bc18c8321125221ec47988e3114e144430b8705036e1b0c3a784b304e3123c27541838306235c29d806d0c461e5c4948291052623b447488e304e24e0c27688f910d6406446090bf06e223742a7891a84e311f43cb88370fb9060e2ab80192461044e91c886c807b0da4359402b877a14643724027a61e09c4168402186da0b8200cc019004224cc3c587cc80430b244908021121e146400c82dd0f4624a401e806d0a76157c43588c11b4a439447640218032067446b816f022624bc3ab852f23e9006646e87a3125200f4164892107a20f3c00c8027283e235c089892f0cc250543c5847d12660e940104027803223743d18929007a0b2449083d1079e05b429880c1106e1b84230847d126619841d2892f0a360086402944911d9006600c82c91242243c28c87a30fba237401e8021004e0be4073802b068d00661648921121e14643d187dd11ba00f40108019004e031417c80e703060d1e402893285f30b24490890f0a321e8c3ee8929007a01b41e8911f08f623b42a883a1289224ca16ec7a305922484036847d240a1f72015c06d007a033411a911f075205b43d1837f0b2600ac010859d0eb21f142a88f7f06ce40d43118303055e0b7430f820a85bb16642c584510cc502361d3808c849f0c8c85141818a76369209fc3a3289103361d4904c807b033401e88d6819b0b24490851d019a21b43f188e906ee47f448a40cd85922484066824f08fa157c27684d909c21e2c1ee40cd807a1012063c37723f9023619192a8807b1e6c3d182c91242093c14c803d019a248201ec46707860b244908299089a06741d48265049e124400c8027018e16642c5866527da0e0423e803d005600841e782f903c63a7c0c0822b083207cc26c84e7027e13b44368865203a0f7c4af8f6d1f5202340c641818032162c0f381e3089a0a640b6847d00da16840108027081a084416e82850506157c234835b10d621b40c0834705ae406480e86d912be436429a42f98592248414c844d049e124400c8027018e16642c5866508fa00ac01083d305f2186c11284a303e6103409f82dd0fd6157c43283df1eda3ec496c8f968a6b2a2c53a84ab874a2032251c3c304590be64c589af263e511c4da424f849e16642c583d1079e1e8c17c8810862b278c27642f9a80e1e6c332424f921216642c58019079e009c18a824f0cce0be420b84ab000a078c10880c70a6e14d42ee8fe109463dd229ac06d1eee093429a45dd8d3224a229bc06d079e3fbc7ff8fe31ffa50947e7453580da0f3c7f28019004e273c22080c71eed12ae3cd83cf05f2104c2cc858b049e199c18a844d1fde3f8c7fe874b0e7a3f5c2ef900085f316642c5824f0cce0c541e78747082a0be4002879b089a3f8c7fc87490e763f5c0c3900088cf23a4494828f11d9093e16489210f1a0c541e7879b049e105420b84d90c32119a251c5b11121093e00c8021049e128a233c4670a7626ea18ac06d08ea033c1e884710aa6154429b831509b20b2449088dd0f361ce4608855d074a21b4545901d0955128e03685990b16)) (q (ReplayFast.packedGroup 6 0xd641af807d0e5e0c3a03ec72f00e6141428590cd002a13340a240358e8e1cbc002835906be0c4401a85eb043243f201ac36306a2001c002803504b21d7428784fd0eae01f4038808f0112011c02580950d82336c23086110cc9025628584fd0a0a143c842800706be0d44169835906221d5c22d80ad03d602547cc8e60812b025417282e91d5502b66608ba718e2338c672817d19d902567248e0b01ae390a03ec3590a0a066c2858005006a143c27e807d210a0464005407d808e01f4044408b8d76199203ec01d008e01f408b40818c0e135203ec00500cf001c1a8835f00bf1cec16a40358a1e14141ac850b008a46440478089003e01cc038819b006a133c397805f02fe0b040d3405f86b20d7c186800700be019c7208e3b056e382a033c00700ce055471282b71ce501be0038e87056e38da033c36306b20a047648ded1d723a2425c826d0d89017e003835f06a20b4c1ac830d00be3b2475c8e891c8212e41768cc280bf017c0a681551c49017e705815b1c9100d600c875d06be142c857402f800a001c1a8835f1d7a00bc01a822500ea017c03382d323a238a40038e7706c6143c1a8850509fa1d5c3ac850b1b9a09648428249038631b46378b970ff6056c0a681070a5222847908e4d0ae2113c6348f3f0a761574436901d1f6e16dc1314067805e001c01a929b0449017e0178007006a089403a8e771d7a0adc8ef8e28806b023c017c0071cee3af41a8835f045a00bc16a8f3b05723072017cd931d7a1cf42f140058e9200140178ef9006a364c02f8071000e39dc04791d1011208546e6804b1d3a092476d806f01661fd441691671185017e6fe80351b26001c73b836306a20d6404782151d3a0a04136805f00e647446e682590cd1017e28283590a1639340cd8aaf024a0f4458240358e663cfc77c8a39000e39dc01a89d4805f019c0038749005e01fc11380050eae1d6461c8c3b0e96017a02ec047031100be033874922b61414285873f0e661d2c02e84cd005e220c41690d501023aac7978f09220a361481192611c12099416f807d1cb902062858505099a0204003802f110a220c845882d011639b474892e9220a370494b8df48117435404592251d31022e00384b522fe440402d8e6123a24ba46da4081800e089c6c38d8f096a30ca033c06703d20204002847d0632001c1b183510eae1d641e187610ae61afc196833304b6022c69c8cef1a0a33441b781271035022e0458399028e0ef4412882b118221341b8880919d1022e66388ad19bd02063a480050e6611f428287570eb2142c3a584cd1a6634c41e185731a06210c69640678e961d643a4800518761d5c61c805f88fa0f0c2b98c35108630a202ec0070b5a16a4741402fa8a217ec2ea8eaa80134f9c4134005801200144558111000b00243a480070082017402f80051f9639dc73d8d751cda018c6f5802f2371017e02f8067110a220c84590d510a6000401a8f651b0d019e90d8f151dde1a9c2eb809480bf3ccc6c98ef90b6602b202ec00d0eba1d5c2e281fd0cc9010600680070eba1d5c02085c51066199434b86b100ba35d47368db1255a39fa02ec2491b9a35947388dc08083001c020805d00be39ec79989931df9017e02e803700a2001c12586a91cee39b403191b880bb001c6ba824b1b2d01062b48f14806f001c01b83df1cf500de12582491ba10036003836306a2096441982ca80131d2400380091cee3b6c2dc800d048200dc6c980ad1df100de1b18351000e09641208e770b72010c2028e9d219e1fd49128ef8801b1d240048edb000e39dc78881010eba1d5c3a5800d1e6e1a8c01b80410cd610cc6c4883510921202020c7491e42001c73b85b90086357c3a887570eb2170c3288f3b22ca129441c816b186234946948d2b0f6e090c12392bf039222cc15a881d073e0cb467240379e421d743ab93291e761294693400d9e221d2c79080071cee233c6e6875d0eae1d6435890510b0e4ca42198f3b006e12946c98c31044e0b2413e805d1bf9002608080070eba1d5c00480051da6010c0068f190ba61a8402f846d086619ac2e18f1b03aa010202fc007000a3b4c021824110a6422c4429156801b3b4c00380050eba1d5c358800d1b16017c1208587265210cc78d8d8920ce22146d087331e39017e3588007000a010c3ae875701d2214c21987fd0cc6423c2e18f1b232e01063a58f0c801b00dc00383630a1e0d4427e875700810026080800706c6143c1a884fd0eae019c004800d0d6200dc020c45b1e5900de08891d0801b003401b804501160224752807108c63812006c05f0ba616ac003873f0e960104618800d042a22c4730405f8ba61aac3ae8757119e11b404a8433110a422c05982410cd6170c02f927515fd017e021850f0a0a13f42858dd903aa1d2c43440098202019c2d586ab000e1d741b1850f06a213f43ab800908b6096433585870b861ac401b85d322ae44dc4428db1023e376201bc0071cfe233c6ea400980321d2408080670b561aac003875b0eae03440048d75006e366c35882951a6a367c1e786ca806f001c6ba80430eba1d5c2e9915708da2214219908b0166090433585c31b3e07543a58d8e8013040403386ab000e143c28284fd0a1600dc0048b4d0d6239fc5df914c80131d2406886ab169a1aac73880370b561d743ab86b11e02) (q (ReplayFast.packedGroup 6 0x6470840d780321832059c0192699024600c8648811700646eb407d803235ca037c0190cf901a600c871280cf006498d406580321bc202dc019221d010e00c90f8808300642d1402d803200b2019c327214500be02481e4801707b40198e88800b001c7648e8705723d52000c00b005e17d40028007044a00040208759000a30ec3ab8c3900021364003835106be146c29d855d10da407439e82d500f901062b88c34807f146c29d857e801b013495a400b805e17d40028007007e08b4005800d1d8617bc08e87571872000426c850f0a0a010406784710ada30d428d930d03262f2a020c02f0bea0014003803f045a002c0068ec30bde077a006c02f0bea0014003803f045a002c3ae850f0a0a0d643ac835f001a01e423d84730d72476a01fc075000a0004003835106be477c1698b130e7a025201dc193229d00d629092b88017006401a875d0eb600ec87c9079011e0004003835f06a2001439e82d5005e30742b8873d0eae1d6401f800b08fa30e461d8c35186e0dd429d8a1c807f17d4003836306a21ac435c825b0b9e0104609403b800215c41b18359050e033c01a87570eb247b423e80e5187230ec61a8bcb074a0fda01ac0010e62001401785f5000e0d8c287850506b213f428581f5045a00d4143857123be474484281a703264e8a01ac0190eb61d740dd81f70b4600bc2fa8005000e08b40f981f506be0d44000873d05aa13643ab87590cde0fe401a86350d62002c23e856d23be124404a865f163e00ec6338c6f18c231a429084a880770de458d851b062900d601785f5000a001c11680010e7a22ac2e7400da4b20c441024001803200ec021800d037600bc2fa8005000e1d74287875b0a0a13f42858001229a175c01a803f00ca17c42d188670b4a025489c80551106435493083fd1c76016c034820d061603c46f28e8f20e901960038e650e9e4b0c0ad8e0e807f003401d80010a16143c003850509fa453401a8005005e010c2fa835106be00fc37a84cd199a4f843a7403f8032003401d80010a16143c003850509fa453401a802f03761d743ad8e870be2168c2d28fc8806b001c25984b5096e3a1c1668e3a80030064002802f001a010c0dd80070eba1d6c1a885050eb20d7c28585ad0002172496185a305a617442f885fb099a22148458035183a334466681c903f600fc66087011c6d00d600c802f0b5a0014006875b0eba06ec02180010b92168c96185f1007600d403284b51f91019675982b71c3900d60378ec8800300640178005001a010c0dd85f50eba1d6c00085c50b4617c43a74001800a00bc2d6800d007617d401a8ec11dfa3d1c2eb913905722214441908b21aa1d3c0e49261000239441fe84b3059900d6003835f06a2001416a802f0b5a003401d804300ca00d404a85d7227201544428883211643540e3926100ce36e4720808181e247da033c2b902ba39640338d9e80cb001c1af8351000a0b5412582cb18c500ee021802f000a001c287850509fa142c7398eb90b5a3bd489c88852116431471292c31e56019495781c5007621a44198080808700bc00280431dae001c73985ad0eb61d5c77a8dab22720ac40328885211602cc37985c30103092c7924043801a00bc00280810b5a010c7578ecf0bae44e4442888321164354862926102ba38647218d81008e019e03d80888087010c75985d70b5a09fc89c92111afa22144418e150116435404840438b5a061c03380d704fe3c1407480430b5a1d6c3ab908b0166072415886f30b86092c77e40d78b5a1d6c28287570a16361c6cf8dab22720ac444290672116362405986f30b861c9c6cb84cd1b46190c25a8d3080cf061c2d680671e0a035c074c88526661c9c78440d781ae387404581551c8d019e03a80d7030e1d6c3ab8dab0562477c71a87270de6170c033408b81e2011c0e04081800e143c28284fd0a1639a48a685d7000e09fc9088d752536383a03ecc1d1afe30c2033ce2d1c6e175421e400d805e17d4002800700ce08a41a8875706be003416a826b1d8e380c6cf400d800a00bc2fa800700ce08a43ab8c3906b20d7c36c8727061e308400687a10f4630d4614851b06de022c804400d805e17d4002800700ce08a43ac8c3b06be0d64393830f18420e7c36c8757186e01f43d48c29010200341498c1281031d5c61c836f0a1e15cc040808b917e1f0480f40819f6e1db43b38b8d185e18d4a03407d8eb230ec3ab8c39005e0d443d28c350a3601f402b90d9182618d4165407d8a7622cc45e88c1109a1dfc34f855e80cf0014003802f0bea46ea032ceb905723caa01acf0505723aca019c2e91c7d00be01780350e8e1d6c00280670e76001c3ae836306a2020401985bf0b76096c003875700fa01941358e8280fb1d5c1358ec680cb304c1258f251dbe061c7a340338eb61d74040800706c60d441ac944d00661654991861d0d761e8c12d898f00c900ce00c875b0eba0204a26872f0eae168c2f586010116003403e86010bd60d8c1ac82830eb61d740408c19107e00ca045c363289a1d5c39d80070eba143c1a8850501d2198c045825908a611c2074c36306b20a0c003835104b6304c1ee83d2810300643e1808081a31d743ab85bb0cc502b618f9338812b001c04a8e651d060aec7074095a1c20ae415e8e1480fb16ec0454035805e47c400280350e8e) (ReplayFast.packedGroup 6 0x2492002c3bf0786017c08580ab0eae1d642cd858d0f4619940029371018626cc4dc89a9135a14ec31e94470d563cca002c59b0b1a1d5c33280010376005c0df873b0e5e186c1878989006e26444ca8095000a0204005405f81560d440df81b907820cc402f43c191be0cbc9b840c3837606e423340ab878206f40df8367002e007c012816d018602aa25dc1bd037e0dfc6e7942d06cd0bc6330838d1b9d055e19581bb003e00a40df83a702ae0bc2252c7e3203a0a5221cc1750349042e477810b03461e642528319066a0cac46989b3134210e44ca44a591be118e0dd8017003e06e494c937085e306ec0df85e88217042c48842cb8e020bc2085c7990b1a06ec00b80290b3e06fc3798117097613540d2846302160ebc3c7853512561484165893d13f6281c905853f0fc20b94460831925f64a82165c6df094a234a085c799097613540d28463021615441b786df127a27ac90582cb26a915463cc892a8217154450089550216285a2a8c5511db224f22a8c5511db2250a2a8c3210a6f0a7c45d446393da251c51384630a461b7c3f28857260a288c29a8a0b059610e229ac1bb037e0ebc09d8715062d13563cc819f11de135447e4507865a141630d874e89ab24ac26a878f13060e6422944d5872e114e2298d7e8977042447744b1929e04144fb44a586423e3c19689b305b626e2247c107021224f223bc38d04b1118e4a39359143d0dce1b9937488a722fc3e0803c85970c7418f89ec858b005c01481bf0372458a14bc16d0eae0e3c8224257a19a0c4a0abd3bb061d042e18d810a82330eb411a828702da0e2c1b382a905560b7405a80bb005903760f990a281af01dc818404da8ae2bac579863b15e9003613283b9048203741a7800d07523ba411a837d06ba4d1406b804d05ae0b4c0e5873b03720d1c3938257250e098c34987270cde05b4283835d0a1a05bc1be811902ae2f4c6138c4f1bc61fb4640879b18ad098e283850d099a15c43ec41578e4e141c286816f02ae2f243808bcf0e7a133212bc0031e7a3c1c2eb916f0d4e43bc14b41578cde141c2868f5126ba047426b82570e6e055c6124257989a055e37481c882332e545be8b891ea204bc08e84d71721037600683a9046a0df4822902d01ba0464131411f823e3d847ce81571f09047e08f8f5b02a23e2a08fc14d02963d9a08cc3a906fa013406e825705b208d471e85c3001a04642ab80b3023e3ba406b80bb01ca48fa08fc25705b2170c3b790451dd2189c3588c1b0cc604ac06081a681670a1c0598280823303740268119023e095c7bd411f87520df408c80dd001a1f548168235202a187c1628771009e1154299811e823303741d4800d205a0df482282350232098e80a81d9009e098a08fd11500364aaa08cc0dd075208d41be8e3d001a41140268ee904ae0b642e18463018202e405f845708a6193c0fe80d7023247ec059811f0bce514c20b83fb02560b2a231c04d01ba095c16c85c308c60ea4006902d046a3ba4331858f0c4e392c06b91e30e760bd2231c0dd01520ea411a837d1c7a00348228ee90f3a1e9c6e1806f223e035c05d80bf2562216c5b98aa30db218d48d340dd801a1f541d4902d046a0df481c825903ae118c10280dd2555118e1be823504b20ea400691a30b8e38f482281c9223e01e4066404d846a00341be83a9009a3ac41a7836685970b2c5e5404d875200340268ee922d10b2e61d8c3926ba2e32006c37d06be1d5c1b1875d000e000416a82d3001a0b2c12c85c302fe201c3d1873d0e76198c23b845308c5120649a901712b111b602085e7082500361be835f000e0b4c16a875d06c61d6c1d4846d001a0a1c14086ef008511b61af837d000e0b5436c82d30eba1d5c1d487a30e764ca4377803708ee11b4087810d13120d8c240817d050112063ae875b06c6010c0be828688ef001c3ae875b044a4dc40fb804088db03fc3ab8c171db22e1a234c287264604aa233c2251311118e8be841c8037006c00880c48197152c06544598aee063a228c2a32565113e3308df2889b1d4c29088128883209401e443f8c0e08a221ed02108ea04743378f508877137c2ae440589ce44fa1fec6f50f610fde29c82b88047008c00e824a87bf1c7438b804087bb137c43a43d3884e0e3c299866108aa03046fb8a3720b90f463308dee879f14ec28b87b91afd0d6690084b0862b0e6401e42dd846a0a0482182dd04b10bb611a80b501ba4bb2172c36d0bfa008216fd0190ac10b6e1cc83690a524dd2166d295031d0b2690791fc858304948d642558d1a1a1c020425384a609541b342bda15244fa00cc09d009a0062045c58f064e0a8c2c8858501150ae628b855c84ff150c13f42b78fc222cc14a42b587ce02f422d429589fe200c054863508f109fe1d290191182333c3bf80cf0cde2eca137d0270bed09b624a8539098509ae1af875706a2001c16986f280d7014440383f30b921dc200cc01900d5098e00c887884970064a05424980320b6a123c0191c5d090e00c874c840b006479c41fd803239ba0f6c0191d7507ae00c92dc83cb00649c841df80324e520eac01925c5072600c92de838f006491041c58032372a0e1c0192329070600c8edc82fb0064776416b80323a9a0a3c0191f8104ae00c8e8e823f00643444119803239aa088c0191c9d040600c8fd081d3)))) (q (q (ReplayFast.packedGroup 6 0x174e1cb84e90fda42fc0c7880d023a24648f088f68b8328b40b483cd079617041d288c50fda32c40c7880d0dea04741788a248ba30dbc9a145c1889a28822dcc70d227d16de31d88028b670f341e48125098516c61be90fe8b5b05fc9dc81168b571b6480e93f08b5304ac0cd45a585460c947c4882300590d2e11a834b0552096c821804f005913561d681f3050613541ad83191ed5168e80c88c10afd168615186388b3f121c81f459d875a4be2278c37b18b100d62708d7f006a22f4278884d0185166e62e84e10bc11666243866c8b2b12e425a8f9a86a70d4c82345938a8e121c901458d9f363e8c25a8f9e8777189c9a84005800a0eea162c00505890066002801884ab001412a43df800a0f7a236c00508d904660028118811700140454347800a0d1a1a6c00506990926002824881570014055458b800a1b420f6c00503d907ae00281ea8053001401441df800a077a066c0050199072600281c8838f00140e341c5800a07120e1c0050385042e002810a82fb00140be416b800a05aa095c0050255005e002801681d300140744091800a024203ec00500f901be002806e80d300140344067800a019a032c00500c901060028040805b0014016405f8c6a3c4a002c8df000a017a2b0c70d1c2d001612080048aa30e140f844bb823a49fa240c3b3010111de0e7868088c70dbc05643c58a5e1dc21e0cdf30c6a31621ddc0df01b200b40f593a0860f0c1c180836687370aa497a43918e160aac188435d89f247948188893099d0bee1c7931485ef0054008814481fb0bec17b80fc85cb0b9498e42c583d627c215ac0cf023a408214bc36d104a209c80c87e30ac2053c0bc426d9f1a052c7b4426b8a2e2b52129c3b125c1033619380cc849f1d6c135424389b609b20f2c00704a5075629882b483830da41e241778a4605da0dfc16f213106f61a9936283770c744564023802a008a0dcc3a7049d055e1938636805f17040174147800e383a085c0bb038104060b88800819b0eb40ea40ab838a090a04ac35d1d5900a61d881e4804b16ec9d2401f8b2a051a00bc3270201002e3ba855c800b23940de81bf000a002c1bf8dcf0c6a000c00b83bf0101005e1bf8dcf002e007c012819d02ad00960d1819d11d623d449588d90c6a048c1cd891d0a3614f40c787ed11de40741ba876a803f0dfc0de81b904b2005c06081bf0372009419887ae802f24ac0de81b906fe09640548dcf0c6a102c469400b91ca06f40dc800b1b9e40541c6838b078202ac513810b128d002e00288e511fa002c1c880950c6a195c32c81bb002e007c0dc892b1216237c1b785250ed600a445f87c1077a0c6404482228017002c04ac8eb05222492040c7572739002e31a86570cb2242c00181bd037e002c1b3838b0589002e3ac8001001600a649588df06de149430c876b26e222fc18c8dfa800b00a447281bd037202040ba8005012a289c06687e9117e200c31a901513da042e9bb8a1e819b14a40de81b909fe3654054903713d902569bf89e4800b1d5c25d800481032394040875709760a5a040c8e5037606f40dc80810752033425d837f07f61d6443182590b3616340dd868501ca198c0608480810323f4014c8e5037a06e41dc808106320eec23b829711a60e2c6e782590c6a030449580291166166c2c68663012a0c6418f8463137226549af810b12b911de0408319077205d400284770aa224aa23bc3b906420f02002c1b9000902061dc81b9010205d423b8005871a191c0024477810205d41dc82c5858a06ba040c3b90b3616340de81b9052e234c1c58dcf04b2030433180810b3616341dc829711a60e2c6e781bd037209640608663012a18d41d683b308ee162c1b7892a88ef25fc4b789670bee14947798826852f234c14b83b308ed163e1da83668b1706ec9a184d5104e294c543901d0a4a4ec2085c1bd1fd500a600b801f005206fc0dc80250ece4ec436c851b0a4a0b540858a4a89ab13549a1457f9996333a2bbc527235d15b619382d489770ea425d44778f3206b2178c4e309a5002e1cc839513cd001600b8025000a002c17880c4800b06f40dc800508ee002a002c1bd03720e0c12c80048ad30db429381788a6b19cc7a843c1815627b2172c7e310da0f72055c8d306da0b9428e80ab14ca28049ac87e310da50f453883c126e902ae2b489f70156158ca2187e313f6209c43685f7018627ac29e853512c515a69bb851d0156158c1b987e3072e0e4c436897314220f7429a8a5685cb0b144698a7b13fa4ddc52e42c582160b94162838507721e8400542e591a615a43c7810b06661e8417243c1872e0e641c9897f150e0f0450b45698632234c1b6810b064e285c1c983bd0ad2234a172c9b906320e64172802105920e14413901d14c220bc4e84551870a15422b4c8270fc6482c53240dd864a03722a8c1bf0372123e16a814905a50b961cc836d037e06e4294848f1cbe0b9226ac82520322304233445386de37fc3b4434188a60d0445d44b18a7a42fa247d24907790b261b682c888cf333c99892ee87830ebc0dd81bf027621ca1a8c51b0ab9017e02f8333065a0c6400288ef11ea0a7c1a8892b117624421a8c7970015030e27082b88157123c2584095876a02060dd81bd1731017e3e19371000a005c00f80890c32002a01bc5330cf5002e47e88e50526) (q (ReplayFast.packedGroup 6 0x3c3c1758803048a207204cc09915ad17fe3cd8b6c84672a842ff8b6d0f3e08cc5b445ff87520dec9ae8aef0a5208bc595832b26bd14a629487e1116605ec40145fb8f4a2da2227c3a90a8608d42278f3516aa21ac6b74577a46600fa22cc3a9046a37cc79a863525150a7e3b18d6e8467062c91f412d8662003204cc385046a4e140e5903916561a04054863508162db43308b5501322cec197800c8133149c1d28577146250da030c265072e0a4c56b8aef270a08d459580991632072c81c80a9025a0e143408aa10c6a15dc0308b550cc22db2096c29315de08d456b8265270a2cac04c8b192072150c0608b55015a42fc1b7901916da21ac3cc8d6f16d102662a18755072e05a41b4829f1ede4d0c22c8671104a04b480c881d199e026411945e185222c122efc19f154117060d18b688b671fb44628cb1267e1bd408e808c8a0706845b4434586f622f43df91fd16bd052e1a2814b02ea178227ac36d203d0f36281804087971c8404643518b7e0952119c2330fad0d161a28350878f136422143458bf6052c28e83cd07961d540b3853b24be138427a87e91b2a0f1c2d983a5073e25d41a289f9142604ec2dec715011916ce1e683cb0bf6052c29d851d0eaa059c92f8345029617ec28e8167079a0f2c98c886d0eaa14ec92f855f08fa136446283f4878f17ec29d814b0a3a0f341e5875502ce497c1e385fb0a76052c28e83cd07964c643aa816724be13d43f4882706da0e641de815b0ac513d60a585fb0a3a059c1e683cb0eaa14ec27a45818e221c24020457d847607aa2bcc3230019140e24c8e80889b109c242916c829711340a5891e89d7153c0b68485084e032c28981d5093605aa261c321068113062a78067033512b623e84438a06371a1fac77f0efa19bc37a85c0817b0e3c2608a37088600da05bc0b7017a00b21f2c5bd0b760bea1e4d0bb0bed0f1e2708a2086a31e44498434589be138452c414b829613844894343a75e104c1f281c48297052c46a83510bf60f2428d87550bfe16cc1a188ff0a360f341e3853b0aba21b442a84ad0db221dc3e083f501fe0d142fb831909d6177c47b43439442146c1e683cb0eaa14ec92f833d0aba21b480e876910ee1f041a194170b0215f42bc84c30bee229437145fd8f3a06b21e4c3510bf623541e4819d11b61d542fe85fe879324b41a885fb0a760f2407f83f5122513ae1cc803d11e1130602a92c323a60bea22bc73d05f50f2647f879711aa17ec1a884eb1cce00dc29d8755078e0f341e585fd0aba497c436885507920bec36c84ad0982298a1e4c3c70792115c76544eb86a217ec46a853b0eaa0f1c1e683c9079613ac0358ecb24bd17f628b891287eb0f1c1e6851707ea0ae2221c80705f50d4646a814b0bfa24c41a8879111fd0d46496844d123e0d44221878d124d110e23f844286a30d4448c88db121a1c3470b878d076e153428d8759124e0a4c4738e6701fe18049d886350182399c1c5853102da109c82f8fc70a26118415f82610936015409c805a8c030f1c1e688b910ae12bc48945ff879a0f2c0b4853d24bd17a624d8133021a464a1a8c53d06a1178622681ae89d7145c28c8a4486a305a41e583cd0ea6146c409886d06a10d161e683cb0aba0d14435833f067a2052261c36906420d161e683cb00160d0c1a2925e8297052c48944c18526274a035c38f0a6601ac01b805503620fcc2e282fa829717ec26083c70792178476584c10bc212cc22683c9029613ac778414b8982178428b853f079217a42ae83c7079a0f24435886d10b22154261814b095d17a677884071b05168619385a08bc3145c29f8755079a0f2c92f45b3833a236a260c5b3089a0f1c1e683c90982254429c851707ee21ac436885910aa130c25784ad024e03fc08486d9128a24fc2fc81ae898317f42ff85e9130a113453f85390a420f341e485e109820fdc50486f510d62164261811d024e286c1d78327255117a6290844d079a0f242f4897b0a7217841fb896510d62164261811d024e055c4b444c1879a0f24260906307ed17a60ce8521078e0f342f484af10aa21b41fb85fa8bd314842f08753089a0f341e483cb0c0227bc4ff836f0a720ae492f886b10ee0d0c42c87c10bd118062fd853905720f341e483cb10d621dc42c88150f82130c1a1833d023a049c0a683bd02ae28322ffc44d078e0f341e48a7d151214e428b82b910d621b442c8855098612bc08e8127021228640ab8a028bfb1e1c49845fb889a247a2d9c44d079a0f2c0b48541024a16cc42f87bb0fe6063c1a2881f0a2e247a2f4c4c3029a0ef22f1c0010a2516662a380e50b3117861e383cd1afe1b7c86f45df870e484a221c3c70796110a2eec39906e51136226890688870dbc2928442889b11343cc892c8bb3148c08382ff2415175e1518a4c888718ec2218dde8bab1fac72990210932126c35a93bf038a0fa40b5444d9226113446d84e9033e235429481670baa1e3c49883990ea60f341e5810724160b2476c87e1063e1b6440a88e111ee141c38a853f1231175647f81a111b611363cc844d0f1e2a242a185d514e61e945148fb90fde1eec2d984dd14cd17562b9844d0f1e2a242748543074a174e21e80cf0322395c3f886f51192472c24585c1a3ae45b2226c78f089a150c498444d8f4a1e3c2e081690ba60f2c1e6844d1225) (ReplayFast.packedGroup 6 0x21122bbc14b0b0514960a588468a07052c3d644d582961eca250c23703d5125e1ce8123020e466a234c31f1edd0a9611a838b076605bc6e18e3d23ce01bc1438469021a3ba4152850b27f1123e770838705460c9c909932b004607b40959334889f10bc8ec4435872a0dca1e0c32f05e90d261ba9458868b1f8c80e8c8109fe3c9c4014301863e388a175c2a319010266191809885c7030482d42b78556079214ac4e11a9d09a62708d4a84671bd40dec08d1d9a06e20d5c091069503b62978455084e198428986cd1e9248642e49093002a127a030c0ed0f1a01840de8b0480c32dac07682331676018455e8e75035506f61198b3b01da1e341a440ed81da2dbc29d8b69037a1e645b641bd96de0a54550823316760e64134831904662cec0de8aef05b60c7c58c8ad716560ace1c281cb0546123a14ac0ed16de14ec5b48061033e2af2119c061157a06841198b6884ef0dfc0f8832301d20764749423381da14ec3c88b6e83570a4c57740ed835603b43cc8b688357018455e80ed16d2177c5b680ed16d206ac59d82330f1e2dba134c2c916bd08ce1348b6b073206f457780ed16d2018455e8233118a36943bf8b050cde41ba134c0ed0f422da20dec29316d60a745aa8061157a3d0494141ab80c22af428180ed80c22af4076826904ee06ac14a8aef05662dbc59d81bd16d50ace59d8b6b073205bc1e98b550a3211fc9fe94490cde2c141d9823513e20394040828b05430c040a2c0f702890a560d58b3b056e09de3cb826984d22dbc5b68061157a06ac59d836f0f1a2daca2c8b55266e178202fc51b007e017c168426996da03b40308abd04d206ac59d836f04ee2daca2c8b5505222c141d989f101ca399c078823505da14c4060838b07820a0412c847d00f6425c8af427783562cec0308abd21362c1413b847d169218541cc8ad7052a18d4361866f0efe2314465901d0f824fc436c8511007a2c6214ac36f0aed09de0a5839906de146c48b855f27fa21ac43688770cee19d4460901d0f822b5c95093f127620ef436386d90b5e18d443d8511114e2c6418d870484d32db40308abd15de0de40d58b3b05262dac1468b051e822d543218576835703b4030819d157903b607681ab0f162cec3c48b6b00c22af413b8aef037b39d42f041ab96de06ac5b580ed283e2a840308abd02de09a45aa829f1ade11fc577886b118236945828235076627c407280810a4a03dc1fd81bd028b01ec0a2426980c22af42a981ab16d603b43ab816f0a5e109c13b8aef08aa09a459d901113e2178213bc1ab16d609a41498b3a84d31e6c07641ab8f2e03b208dc6570aa605bc22a852f084e1224a0a90c70b92071490240ed82362dac076834515de018455e8e75160a0bac3c880ec82371e34076c34515de2db42ab8b6f01da2dac3d4811b160a0a540968b1881db2dbc1a28aef15422db41bd875302ce507c0308abd21362c141d181ab16aa1e8c59d827708fa09ec5a488c5104e21b430a877f0efa0ef42ae866f0dea09a418c84d90d861d3c31a86d90816200c76c84351166205440e86c901da128417182b3092e0a820d5cb6f00c22af41a28aef21362c141d18aa116da0dec0d58489118213521a2cb6d15420d145b68aa1053a2d540308abd1e822c143d1844e8a4b2cec83f93fc84ef0e54550837b283e157c43688771dee1f0456b83bd039609dc58c411b95420604460811a868b2dac1a2805689ab1dfc3379204889f0a3459d429595424ddc5af423386f60a52030c23300c22da214ac7e3203a377c14a8b5480c31e3c03042338316155c11981ac86930a445b542eb85222cea08dc37b0fc221ac459811b1f6d0ade1498b6a84671e44030422f874a1d540b4901911820bac40e41ab8fc221ac45982b71f6e2da408dc11b16bd02661be82a3190216ca030c1ab167601845828b6f0b46209404c8b19074a00f20d5c5ff01322c640308b0516de168c4598d7f16bd02660308b0516de168c2a1809915de0a3c1468b6b167606ac3cb8b6c835721ac2948aa103462da40618b5e8133018458280990f2e2dac1488232813301845828b6f16da02645b582910ce62b5c59d8f51023a06ac0918b2a83570cbc151808d0e4e364204cc061160a2dbc2d188b3104a0e9404c8aa127d62d5429287a316760dbc1de93b120122b5c18c8efe813301845828b6f0b4622cc3f084ff100602a431a8fcd15ad01865b7822f0692018458c80990f2e2dac0d5844f0b810186030834995de1e5c5b5829304671e6c59d40618eae02640b687d5025a2cac59d879716d60c7c030422f96de2db41a48aef06f208cc5b5829316762b5c1d48817165608bc45980570bf508ce57787a316762b5c1bc82330a860e9419684d51ed619bc1ad877f0e0e119e46480cf0fe2333a22cc2a3064a3daa1a4cb6d16de02641a48b1906ea119c5b581ab046a0ea479a88b31bbe2d5422c81a30a362da2233cb6d16de0d2458c83750f462cec119938515ad0d260968b3b06de02640b68017046702b459541ab9676018418d8ad7270a2caa04cc09916da08cc0c5879903550266550823316760db42a183a508ce2bbc11a809916324dcc3bf866f0c02225c13b834900423cd44124601874a1fb44138ccf077a033c18d8287075a2caa233caa104662cec1b683a50eaa05a42948ad72032230423381f31656))) (q (ReplayFast.packedGroup 6 0x4f5c1a040d78aae181427c84050aae1814733838b0922035c25e90310d664492302c38b0df6062200cc5570f1a1c342a693af099a18140608019092242a2302c0f1035a064c1db8e17079242a4346805509221bac7a444bd831240c40c9908688b706b4273870d0a9a0edc22d42bf8a9a062427c84d683b7155c02e870d1d360afc2a684d72152142424c849b22da06b412a874702d6076c3a584bd045a41e225ec22915a1100629880c1084e100215fc1ad076e0afa22dc13b0d66446c1c5816d099a475c27c818903261b7c08793af0da60abc37443c98c72070a085d0790de101761e4864707922d9c92386bb07922d7402e879716f211fc27688770f8221bc3ef86051686042c59083690642042401e92d302c60e54599811d161a1f4c22d410b8f2e2de4299838b285647042f4860105222b7c58681cb0666228c303810a87931aec02e83c90c6e12f492346058e221a7a25ec06b0c0a1364a1483990a761934412882b1182213425e83f48c9b1e5c1cc86990d6211fc38593fc8c0b1364299942b0dda470432e864d27aa18042c086050e9e106426983330d4e48f231bc6bb00ba0f241cc942905a226f443b87c10c6e491c385c66f0f2e0e6434c867320de1b5e1cc803d15f11ac601e8b148d3300f458e463787921aeca14805d0f2e14cc2ab942b238218040d683990716153c34c86b303261b5c0c443c98aae06b41e48b1116721aec59b85190a7601743cb8b3f1ade11fc437813f0fbe2bf4a1881090c6e0a2c5914637863a13ee8f481628793155c0d68b390d762cdc28c853b00ba14cc2a780c310d623043cb942b2382175c59f8601164606041cf8afd0d320394176813903da13ea02ec637006a155c0d6805d169e1ac431b86bb27ba1c5c38586bb27ba18dc358805d27aa26f41e487128e2f0dbc1cc853b071613644de85a7007e002c43b86f50c6a0c643e085f70e26203c09d8a4d062601e41ad82a90c32097a389cb29079e2c3a31bc05d0c6e2d42382c5f7166518de923805d0d764f742eb86b127aa2d3c4de88770f8221b480e839906de402431b93b08baf0c9c2eb46b180ba2cd227ecabb1afe2ac202ec55700ba191c27e81ac8c8f13845b344fd8c8e155c3d484e709fa1752323c05d0cfa50c435d93dd0d62203c32387168d631ac438a87128d63017433e94310d764f743898647873214ec37a86470ef919f62708b648c8f232c3e088c5203a0e641b793b127e218de1de80ab8c6a1b6428893d680bb155c0d684e70d764f7402e880f0cfa2d0c5bd8b5d0c8e2ccc8e087170bee0e4c18f87111056114c6d9884d0db218d431d84ed16f211f405590211c6618da33ec05d101e139c35d93dd0a761c142ae86f510da21dc80e87c10e2e134c358871d07321cdc9d886350cfa116a39bc03d163d1ca61cc836f108611f402f471d96722d046bf8b108e2f139c26986b307161b5c9de818880bb139c02e870b8276478202ec05d006a139c35d93dd0e0a1bd4385405d89ce1aec9ee838b0bd21c4c37a87150e0a2d0c5bd8b5d16660e4c18f8db30c762de4070816b0c320172389c4e70e17064c2694705a82e169c1cf8b228dff13e491546fb8d6606b201acb67164204245bd8b67006a2c82378c2a3062d1bae32f864f00811b16362802c8c8f191c5bd46e99e460d72372c0c316c51b8628d851716c91aee1e9855727d61ea222dcadf15960c5456744558dda1152200c45b0802117a2efc3330bbd0b5e393873305ad0b0e00382c289f70e2c359818909f6153c35d84730cde11f46df46df8272019c02d80a68daf043c31b46b3816a1aca31bc139026618da364c6c902d513f60c986b101760654099813b0a9e0e2c0b6805d275e0abc791835d0da6062435d84f909fa024c86446d3a142011c20c435d8c0a183c020405d8a9e12341ae805d0d1d1b4638884d28d3f1c24393869e8b530ecc2d446cd863e0c8466246cb821200d2364c49b0fd51b1602d842a8d7f14248b646b1827204cc02d86b08d77153c1c5847b231e10bc0c486b38176019a358c1330716019c08b80b5031213ec053467b846a19ea354c68900811a6638892070d311a9e05d86a3808e00da350c117005a02d401b469f8c020bea34cc5570e22134c26c84e705a212442bd468989321b5a33ec0bb039a097233dc38b0da519c628087ea8cd70da49c44669a5da00b230cc0b50c31182e2a587eb22821332233c46707e902ae04880ab0c161f22332cd0d1a0e35fc664466186421384005464589ce191232bc5170a322ff22b2c51915822aec23f818109c21592328c05b06cd192612c825d0b763e4a323cb6716662c8429bc31d0a6d191624683f48c7305ac09c863780ce113e02d844e86370c6c56645d5891a1752008c01d0022045a311c16d046a16b407980808c3f496c9204145828a0a020e3c427218e071a30ec1fb0155186605d802c8c1b0bcc1f2d33503d50e360848162858b147428c8bb685170e341d9816d046a16cc3ab82ed01ca27c4162830701760a2c03580370392014c1f286eb0cba173a300c65d0c9a01022fdc32503960a8c2fd8de68bff0cb43768dd2857f0afc70b45fb85f2208c8a18237021a00b226ac4d50aed178628d855f10ba4afa2efc1cb230208a22e4c521276117062d786e3114214922d9c75b2149160e65e829318bd052e322888f0296) (q (ReplayFast.packedGroup 6 0x29407381f903f600641bf8329074e066c25181cf039a003c3a0880507f60d9c02082a90862069a073c019014a0ca4111822b039a039a16ec2dd0e360104300834085bb4e1c01c882c81cf00641d385570e5e0c3c01c83130552204409e8668814b066c00c837f05ba4f0405280791f7645d4892878320ee003c81c8591055e0efc0f240a583360b74327801906fe155c182807121e644943c1800f20721c4484680a5081a0efc40b40a581ce02941bf91750a964f04a02916d081e1a3401886a1034d1c4600c82dd033601c41bf80e7014a193c8ba854b0aae1244207913b28261e6c01843058c9e088c182822a8acb2abc2b28ab8881f0dfc8ba87fb22750c160e5819b05ba152ca02801906fe1cbc3a3876d069e134c26683bf00ee1fba16ec64f03360b7418290e90422086487592690b0a103c2a58475081a11ba207c07500320dfc2ab8089008a011c0d380370f650c1616e87b70c9e066c00c8557010602141bf83bf0fb21e44388840d081e08940e781cb0fde44fc3f583051e4616023e3c88b1ace096a3dbc54b0aae124416e819b2152451c26746518a9611d481890a90ee90b7616e80190ca21c5c3d3c4e70f8d194632792f705bb193c00c85570922152c1df865124aa40c485484752642476c71382dc8ca3124411587470fe50eae5bc847f16b9066e00c8557066a066c3288715149a0d6c154801906fe0eac19a81930aae3a6c0e184910f6a073440d87a68ca3155c00c819b0326153c070883302d6126c267419b875606743cd87910a9e066c407813910661edc1d5854f033604e4099805b101e05bc1bf842f260200c48b8886304b6072c32848338f360cd41bf81cd10661c5c83b84a30b0a01143d94833839a088c3e580450c221eca3c1d0c1224a09621fdc3a70b6506ae0ff81ab001e0d9a16ec54d0f06135a08cc3fb03fe0462155c3a9046a0dfc88f8801033604e416e92aa83570aac10081aa906307fc1fd482d8c02097a411d1dd24ee0b6240fc54d0ca91bce44c86f3246a445a40dc1cd2255205e39c87ea8ff31bac3fc47ad8a96039c86080a50f59204609e87fc900b0d6c11c83110e3601023e3c7c70945200605f88008a3f0c4c18882130a3d200605c80c10f6d1ffe9c9873909991ff640781a7073718640bf813507351fce2a5847508e6475c21687f28ff7009431386630f161a523fcc05b06991fd6113945320ed1fce2f6910c8fdf126c02d87388fcb42343f547dd8eb61bac431409389f213dc049474d88261f7420d46ff8dfe0fd2286c50d0e991f7602592ea8faf4ed494447d1875208d4273837f0fa247ec04491d1039a228a3e8c4e70e964e043a387a3094608ac0e681f50a9e03944f887b7026610bc23984eb09211f3603c807104551f2e0e682248f93001c25146f380a20fa43d942f58aae00643cd82f50106197c30d83350f12089400781cf03960dfc3f586d1077e1d3217ac3350cbe186c17a822b045a01e40e787890e2a0e9c28383910de519461bf83ab249e04cc15786508f8f032c44c84188cbf064c0d3464f8786006216ec23511460b7421581cd26fa00b225ec071229e02242a780bf00964dbc327865f032612f23e2c25d04b21bac1ad8688897b1b442c084bc8d93069c1df925680cf0dfc364872f0c22181c3e280410dd608e49b7825f01721db403384d28f8b12640d3819322791b2636481a68f8705c484447b7834e0efc26047b39f6a09723d7c1cb1d2640e23d6c7390a251e9e12c9159023d1e2689084d28ef3153ca0146c98326128c0e686c88e23139c2a58710886308e40168431014d1d9e2e3825f0776198a388c2bd0ece11d485487110eeb4c8434a477197a62f1c09f8bd08edb449403b84d28ecf13e43f5913f20621c548464763a782501408b45c784be171c12c4761a2e21a5437583408ea307fc09e919c8e73142c9c58366814f00b430c80a6899f135c39884ce8b971d3c2e587388e9b12649c58f2300811d0609a805b060d1ce69d9874e8d531d1c39d86070e723c8c3544739a716133238bc7470e5e17ac9e284d28dff0dec37f4713975e345462e8d208e1711fc09f46ff918a511446441998332030a37dc6ed259619e2378c4130096106a374c4d102f91b7e1518715075a0c9c96792a888b704f409a845a8da7010c01c46c598ba2d9a2eac48d0f96175235dc3d508b91ac636c85108d4f18449cd4481846a120234fc427091211c21a1c4e706851a6618f944a8cbb2c4459c8a9926ee2d021a1c4890a9618541a1844c8c7318e45b345d5891a152c2ea806701b639f2326c4e117f518e65548b2126ee2dea31bc36f06da2a9a302cb1d16c62a949bb8b768b1f2d9c5b1813f160513ae0b5845a89a305c495144bd8dfe134498384990dd5006600c93f688b71b1405c802c8803423470b816b08d61a1c12a83e906ba104a1e4cbc5153e041458b4261a5a2474c1304351883610542df83f2868308e412f431b8eb208d42c742bfa2da10541a8841a8453100473341db86362b2a00cc557003206b202ec53109d5006600c805d0e1a0bcc1db854d0716038426984d7093618640e182bf008e076a09dc25f04ba014c02d40d780ee41d200cc05d0aae116c02e870d0f1a3fdc06b8557243a00640d680f11fee15343c383b70e8e04ec09c83c90e9621fc087805304522b3c5658add15aa) (ReplayFast.packedGroup 6 0x9602380130aae0094273854b099e3a6c179867109f21c9c3d4829b089100960098557035e011c27387f32382152c0078195013e1bb417d81ab00d60eec333835d03ba00948398418813f004c2ab804709ce470400787a90e1a158412a93ff1dc9011e2ab81ad0026028c07080b100b2027c047808908120854108804705b21cf444984d28163028c07080db0026003c2ab81af112609f41c3853303da0b7437694330311028e009854b014602c426790a90d721402058c059011e152c09c809f011248740248215041a43a416c847b0e7a475a051c16f001e155c248827d016206ba04fc059011e185c199819a806b139c2a5847320420af415590f5213d004e2a5800f0aae3d140d781ad006a1e5c1c780a30922004c4498197099e3a6c39c87271c3618ac17d40138f2e028c24884e70f0e152c00986711d3644b48d4872705f5004e1c78757032a04cc09c87ff013e004c11f86310c5e4c0204fc02d022e027c01b41ab8f0e1e5c2a587330e7e11bc6b182fa81470e3c2a580b11126065c26785090e72028c23840b18a661e1c3cb854b0fe611d4854845701621dd201ac557035a152c007803509ce4ebc15b87a90e1a134c0d5911b08010ade27386150baa1a3a0d5c54b09ce4ebc0d6878d0e1a158426982550b0e1fcc34681390c1e06ac2e59269279d06ae30783370e7e06ac201821b0b9d06ae3fa8d77083100d62ab81ad001e09f43c682b708fa1b04181889301c20b740d580350f110c0e13e82b70d821ae423e878d0aae06b42a5800f08f6140415584cf027206ac3bc803589b213b44368877203a1f040fc80350e3a0e8c39b828d05eb17dc57241ab801e06aa15bc27d0aae06b42a5800f056e224c07084cf0a1211c41fc86b5279e066c16ec7330e96134a15bc27d0aae06b42a5800f08e611d48c590a90cfe133c09c907703560aae399874b23ad09f62ab81ad001e12443d4870d1d2e09f444980e109a61d2c3a381aa84fb1fcc179874b0e8e04e40d5d3cf03370894949822a830f08d40d541479662225c54b400f80321e8c007406789c22d8a007c019001e04b41828019001e0ea411a879b0dc200d429d8067028e15742af84d9283211f480b843d0c1609f435f414790d621b479a901d0335019e00c879b0a96003c1d4823506fe155c0b787d7033a03949da8739066a0aac3e883c9022a019c89f86f30ffe1c9c7128e151c3238d40c3814680cf155c9ea87b500cd098e562825da8762cca12bc66f08e9088e889882283f32c2c58186cb15f1066e27e8ac2801f00643d1800e831b19cc168411f80960fca052cadb15922b4c56f85190e15003e00780190f221e6c3708adb15922b7c1f680798ce61732033c4911f2100c630c817f25e900be5608aaf027e2b12007c0190aae00bc018807900ce00c40178019066a186c3e684e706fe0efc05282250f96072c00782f50fde06743f240a587f21132033c031005e00642ab806700f30dfc1d38329014a4f0408f807903f645d489287830dd60d3c15b411f8e2a0dfc8ce80390372197c2d68e66814b1c540c98a4d06260e441ad82a900f207ec9c787f880cf019c0188019078601c401787910f36453c25e8089014a06748e8873d009643a4a0f8b510f5e49ac302847d027e163c57c86cb1615029603884bd01121d1c3e5406780320efc000803106fe019c03c84090e2e098c25183c1039a1fbc05284f70a9e1eb2052c893099d019e00c83c3006200bc2ab82230456073c0e5874700ce1cbc1df837f02da152c3544031805e032c1828031005e00642ab929d06fe17bc4008760806300bc00c837f00620ca4052871504ad0296111822b039a1cbc22d831280772ddc56192f116f500c62a5864f005e00641bf8557077e00c401d8049039602948c485ed219a135c27c849b10021a9436440a58aae00640178791084e0dfc4008761260100ee2a5822500760dfc39d872f10021f12018c54b045600c401dc5e7231100c61158223039e1cbc0e5854b0a1a2782017c01906fe155c0cd80a5065200c4a02803b005e01e43c1800f000e0c0c3a08e9a805f152c9e0940525ee01c487991250f0640e40d3802f0d42139c38a85ca8077066c018801906fe029419483a70aae12443da8001007601e47dd8783001e0c1c2d882110ec6047a01dc03100320294194818d007646720c6c7b5033600c49e09405019e006405283290aae088c11581cf03961cbc1a0831321b6047403b865f28521a8401a818d0ac900c600c837f014a0ca41d38557006207e404280830fb21ff412e821104b20d6c1b187410e2a0c4212ec37f06520e9c04187fd010a103c12e81cf05ba1c8c1878039055219a216ec54b081e0b7402082390ecd0976112825d0c921824300425780720c4c40d90cc83f300c400c837f014a0ca41d3855704ae07ec0fc8211060a0fec8e8830b0f650fee248912d08e90c163c8801884af155c2488031003202941948305009211d41fd872304ad103e38d938687f7029400c83290aae0c140e783410a96124434a862d08e50d062a586550e320952182c37f0652089439780390626204412c403180320c14018430b84b209741ad88050ede18041858688860b186c3d340e7a4aa1942018c55709220294073801906fe0ca41d383051f7a1e44397879b0e8e1924408851f0062110a182c0010aae))))) (q (q (q (ReplayFast.packedGroup 6 0x28e057806700261e5c05141e796660dac1c9831f03ce0ef2101c36b06d22b8a051c00f276a028c57b8b7b1666190c9f440a3a7a6146429d855f10da21dc80e87c101460b8495f831f166102be007806700261234057847d08fe0eac59f853b01ca4ed40ce8475165e0d3c337839f245902be0338013015e067428c8b43276a2c8c254839f0cde080c37a80e5260214242028b34815f02bc2ab823f8f3606ba057c067047e1234007804d09760a7c29d80af04aa2dea14fc5e116ee0a7c55344bb95222bd457b853b09e1123603387a3056e2cd223dc00f23ca2ba2237c54f01ca11ea11fc19d1686067411f428787660a1c98b835b1f121302236d2bf154d116e5488d9515c5115e033844da76a004a224c36f28b111161b0804080cf1f3c03344438f2206b2033c63300ce110c23f8ac08887019c3198ac5001e095e28c853b0abe21b480e8ac1155a4f7c3cd82931569019e3198519088611f423f83ab074a019c12b44438c66110c007853d0a32157c436901d16f20f2457b82930f362d0a221c5190a7a157c1b1c36310d510c60618aba881f38ac5a04409875a43fa201d1dd26751006200831f0bee5084969440197ae17845f843fb8c4600da1fac007030d0b7e193927a80ef0c9c03b429786da0fd414b93430fc2055416f43f58ac60db414b815b26850a7629e829c87db11fc428429d89c21cd2015c7e3018d004e0158b01285200ac0098307051e2d62009c02b00261e4c5ae802b07220a74009802b0a761574435819d06c62ae21e1c8c907e90e462708b52853b004c3c9802b16ba14ec1838b53153a063e0619061018d00ae0098519072200ac23e847f07da09041e18b7716120fe414e88b3117a2a9480c884d031e0fde0ce8ac087870fb4015847d0722146400983c316160a7495f87931526407458682dd033a2aba1e1c3ed048200ac23e83910a32004c1e1879316f60f2414e88b3117a2aa480c884d031e067456243c387da00ac23e83910a320e8c1e18b4f056e2b0c33e8256878714ec1bc92bf0c8622cc1fb803e831f14f41d08191031e1574067811d07850fb6015847f08fa1464009800f15c22ba4579879315ee0e8c15b8aed155a138412b42558a320952015c3ed001e0e44009879100550fb61f6839100260fec007879100310ffe0ce93de87f7003c28c853b027e157c436901d07f32ddc95f8af2805700ac58543f7918219149ea43d789da21b43f183d687db1e8c00943d995ca214459843d79ad6214455343c996f64afc57b43c798164afc5ee43c389b240821e0c5ef1d850efe5f28bd487770474067866f26110e463cd801286c7230480c854b26164cfc658850909750d3e5528d6b15e5027e04f8a92815f2aa40578af680332bdc1478b788027004c00c9426868f0dac1b78c8a8683053408940a780b6029a167c38b0bf505c60b893ac852f147414b40138866004a161c2cf05850cd626d83f686530e9c2d8431389ba0ffa073c39f01cd0c2e0078060859701c48ea42bf846a1c1a06ec3ad01b9022e1d6808a856b189c23640e7824e0b2a03bc385068d004e00982bf001e4732009c51900260afc23e84e7061601dc18980e7066a14f415a83290c8d0ad698782b527f50cd61898519158a14ec32288c9109a50644de43298c8a10f446480cf1301039e18984e70a3211fc23e80e7019e0ca429e8c11032213843f888c907ea354a194c4e7181a14ec1fa88c9109a030c602430b856e11fc18540e788ea039c2f682bc86270e541cc839717cd0c3e1ca839916190c2e0078b09051a2bca183c00f15d50c1628d836f00150c0e1b7836d1775017e1b7805e85eb0c841b4800a85bb14f446287ed10da32c4977933f199e157437a866f023a033c1e342bf966a491c00982b705ea0b7459b40778a96139c9d7870d0b723a6c8eb82bd093645b415f80770d0e45dc1ae874d0de2141c04342dd8f1a0b72133c37b04ce21b212bcc1105a2033c12b42f580260b746538d0f1a1614ec0c088c9109a030c68342dd88fe2cfa16cc5190a2e34f2155c63b2761083628e8519174107e61c287e30042482c18c8345180d070e1ec83d709a9004e009924680572b8458081c31619004e106802b0026175c0fc420d801e509c16c800f0556083416e853b0bc22bb436585d715c50b76007941a841b0aac16c851b001e083401582dd104e20ac80e884d2762157c29d8af70c862d7216ec28d01450b66106800f00564f42155c00f041a004c34183e284fb13846a942558bc24afc32184f308890836015820d168608fe29d8b41047e178459b423f801e2b9a106c00f032b1e340f0402b841a065411f83990a7600ac2eb8cb30abe21dc3e086d68057003c57d8ae116020c7c1b5802a847f1e1c586820d832a003c3cb83e283cf20ac426864709d9065657e8787003250243cb819503ce04fc59f41e7851e348a0e2c0af15cd070e29d85e083570dac80f41978bee2cba0cacc7b027e31f2058c0a902ed028e17a8af4813f35ac5704047a3821bbc020403583ce014c0278036804b011435140138026011c27380250c2a1a3c24682b7082600d416e90210da22264934915c806b0adc24684e70d1e18548e0908d213e00d423a81d3038900962ab81ad008e004c2ab802501c2036c2a581af1126065c1c385e903da133c16e8e9b038613e439392b10311) (ReplayFast.packedGroup 6 0x2ac1018519002601843a2816d02762ddc00b847f068d04ee26f89bd10da40742d386f504ce0e6429d813a84a312846e440ab840600bc1cc853b0a32004c03084df0b4e26f4380886d203a0944598836f27e21dac055800a84bf40741b793f10ed6002c36c86350632180c7458b8884a3018428c84df04ce097c1518519137a21b480e85a70dea0e6429d813b15862b7416783271e3e3bec3ad861c82770a8c1c2836f27e21dac00586d90c6a0c6409d8d9105aa218c1288de71555097e28c89bd10da0e6429d82a30fc60e1412f8aa715ba0c9c2b181cb22a9097e80e836f27e21dac00586d90c6a0c646c88e8b151d04ee1c2836f27e21dac00586d90c6a0c64909802304be04ec1aa803900f64aa20c3c635030d080e01783990a32004c152826900c2137c2d382d10e0219bc58782030f2e2c7423f813f15f24e0c565420387320b4433785a70dea14ec5718203051a002c57c83190b3a2b2a134c3990a7614641908369062a002c41584df109a35bc3cb8268854b00bc1dc85570f5200bc28c82638026018426f89bd10ee1f0418a83990aae1cdc565861700be4eac394402f805e2d0c009802f00c2137c28c826704c60a941b18365069d0db66f383270c5641f4749436587121d5c0098d1f00c214642ab8ae7156a2cfc0b7847f051e156457e886b11820dc4591840913e208ec0d7813703da038a1a7c2a504c6004c017806109be347c1a74363854a098c009802f00c2347c28c826709be2b9c55a8b3f162211fc14781bb0ab22bf4591886b10b22b3c07289f1023a4f2437a903316710d3e5738b3f07da2d021a5c2a3064a3e240f58c1486833e242d2816b24f90a961318013005e018468f851909be1574436901d0f2e103a131c519002600bc030826709be347c12b826305490cfe33d8005057d0a960b68519156a2cfc23f855910d621b4460901d06e206045918afd002e0a2c38e42638026098c030427b8f86045a131c7970a32099c26f8ab51682098c58882a515fa0e8ca0b86f50e022c8c19382a3075e4aa48a18137026207ac0b5844e84c70c4c59c4187846a0ebc1c5816d2086096c43180b5030e0d9c14080df0695095e01793f681c71bb42d0402f805e038c009806109be14e428c879b0f720f22071c5190026095c03087a316f2038c29c8349028d038e590819d01c5095e0098aa900c20f74436901d0f462de42db81478f362dea08cc4af067e36ea071c4df158a098c0648579161900be0a3819d0026146403084df04ce09ec017879d158211fc12b402f8026018429d85190aba21ac460819d06e21e743ab838102da14645608ab308fe0e9c01782350af2046404080e3055218641fd431d90d621b4460901d06e22b9495f8b3086131c042624307965e060457d427b802609ec23f80610a32099c3d183f684f7146429d801300c2137c2ae886d203a099c1ff801300c2146429d84df0aba21ac460837104ce09ec00980610a32099c3d1853b033a14645618ac1005e0d242bc8ab084f7067455941478f36051a122caed10aa1f8c26f8519092a041c0bb9319086e12ba0a3c14705c2137c29d85190aba21b480e824504f611b4548427b8fc609ec6b58af4848b0b8428c853b09be157443588c106e2051c28c855d10da1f8c1ec83d708b62a441848af4828f1e6c3d182e1028e11fc5bb82451549051e170853b09be14642ac886b11820dc443687a306fe0c1c0a38519165e04fc57d430785c21e8c29d84df0a321564436837f063a15e41838aa5154e0d2454a431d8a76137c28c855910da0c742ad832b06822ddc1a3c13f16150d0680e85b705d62c7218ecaa5027e2a4a183c55b112e2c7a170c01300c10b7e19386ed1e3e4d2403481eb25510a7e36c930484cf0e943bb424584ce0f72064c3a10eed01de294836f1e1e08bc122880280cf005c1b280768027004c7fb80c900ce0a7c16f82e1060e0dac5ae853b001e0c7428b82d90526321a170c79700ce032414f82df001e0d1c9ee82e1063b0e440ee42e18a762d7216fc399072633da0eec00b063e2c9a045c715075a05b41c3832701160a8c8e082df0ea246640208135019a4a1c0ee802d05aa08ec16142dd872e0c02064c0c900ce2cda14fc44d0aae03240d6429786da147429e8397052e1574005834127f50a266ca8cc8831f2eac6878c791a0e14ec0c7402190da21dc3f187c10ac6008418f815b19ea31cc0bd803e81931e440338b5d00260a243d18067033a14ec00783a901920b745da8307053e2a7216ec54f08fa1ed40728fbf09ce11d426093af0de21a2c1ae429f86ee157c43687e323fa2d4a144c2890f22019c5ae428980ce2ae4033853b16a60d8c061425588fa0b720f3c86d0fc602be54e8d951629028e18e838c80cf019c009855701461e342a789f11efe1a4c0728475260204cc09c84c909961244216842f005a0f7c05780a1051102be1f480850c261062051c0670026003c05780a308fa11fc0f383ab15e603949da853b06d611d4597866f08d1079e033801303ce47945a841e7815e004c033847b06d614649da82b7164a4f5434c40a3815e019c00980a3276a079c0078af68147028c05785190a76157c43b87c108ae09541b5829305c20a1e18f8b2e84ab02bc28c8067002614ec2af88770f820c549fe866f0772003c2ab8ae301ca06bc5638333050d)) (q (ReplayFast.packedGroup 6 0x50dc9058d95203e00846a48cd919ee4ec4103824d1919008618181a910ee1f0480f886d0fc63654905901d09be14e41cc85a705a21bdc37e820303f208dc67a825f004108de80e839905a2080c1038237191631041469369196d08de1cc82d1007e07643b4862113961702103c385021634fa0fcc297180607e40ec8bd8840727cc66b803f0ed218842e041e99a8a350c29d81991a7507664de817b807e21b43f1817a835700bc3d18b3681571d541d1936710421bdc37e80aa815f1f8c01780ae832f08ec016413185122eaa085c32705d5040e5de82671701019609387012065018e1c2816f075e0c9c151921326920b547918f1f058601a4128402f8a32004c0858013005e018c032878d0a3204c43c380610a72137c0d4886b10da206442c901d032e09944f88f7f1c0e047437a83f9098e11fc08183d9063e081a0cbc02f00c601943c683b903c104c6009802f00c601943c68519032e14e40d4886b10da406480e8fb90f0e14641e3847f055610047038130832f1e1c0d585f703b2160c70381970a7a2fb20ecc28d052232420d5cd570526324a098cbdf051a0efa032c51900260194085c82b109a06a40304065802600bc031810b00ca1e343c385191cea018429c84df0aba21b480e813116161e34030878709be14e428c855d10da40740df81319cea1d6428c8197055604c40d58cb9098632720e1c0bb016a07ac2d441bf85222dda0d5c7590e1e0b3c0ab85670782385a098c131032d06a629c843a82630e54148803d15b60b3c58e40e982de154419380e91d25046654f8d6b15d903be09381251565018e031802f002604c403087870a3214e426f855d10da407420740658262491a031c02f0a32004c03281ab02620184591853909be1574435886d10de21dc42a901d0fbe1e3459f8787168218ec6ef876506760cf436c80630bca2b3a031c75310b2049c26f853911f6146407f816116721254121872d0db612bc40a80ef00c61c0c21084230385042e09893f680cb00bc3ac855703560a8c03285790faa06fc0b681a880cb06ac01787590a32004c0f4806500c22bf40648ab5059e2b3a032c1e9035600bc00982030a32137c29c855d10da21543f1886b05460e1401783b1021607640b78f2300ca30ac08c8b8a80cb0a8c1d8832500c9076628c84df0a72157443688550fc621ac13b811917ea0324654410b8f1a146426f85390aba21b480e87e310d60a8c1c2810b01d21c4c0ec8bb10c761d9436c856c83b321543f181191a2e075e80e87e32019042e28c825704ee16dc65580c917ed03a60e58759070a379c11b83b1054605bc79181d903ae03a40f58e1702160bca13bcb9f01922dfa12bccad01922fe2101c2a3070a0ec45d6878d1a36080c68e924502de3c8c12b8c2d00cb3644032871f03f6428a12bc3251859080e23f859b1a2107a60d5802f05c21e4c10182570db206743c5851909be14e42ae886d203a07a4560900b1585095e1d88759070a0a8c0b68367046e3c8c191914304ee092c046807b2145080e01781ab05c21e2c191802f0546146426f85390aba21b43c9901d04062a9c552863b0eca3c0c54742038a32137c29c855d10da21543f1886b070a0d1408c8b6483d314e428c877701920ce45859459161106ae01780130262018429c8b110f0e2d043c68349167d04c63c8802e8233059c24a91fd02ee041c08c409f84761022040c3b9248d00be04f802f0a32004c040813100c214e426f855d10ee1f0457b81ab1665059626f800a82631464101813100c22ccc29c84df063e049c2ae800b10d621bc19d88190fbe0bbc0b2816303d201fc07f85df15bd080e09886cd0a32018429c84df00160da4590408184ae027c017851900260204101838705be018429c84df0aba21ac4369019203a3ee456283c90eae379c11d834b15bd0b7e0408af7051a2c32101c013005e027c12b80810a32018429c84df0aba21ac43b90190f823ee41018b0d158a2bdc56f829303e64cbc5bc4203872a0a3401e8c6e810314641c580610a72137c2ae886d10aa02045b38adf030f0a8c19281cb05a641ec6c8408180c2146429c84df0aba21ac80c8fb910da40740b68203075a08d45628b2106d2061c5bd808105522b7c122c67b02560afa0c3d3790ed6061c5bc420380c2146429c84df0aba21dc3e08b21061e00f2098c3931665029615183af02de020411b83851e460b7a04fc203005e146405282e109be169c4de8701013e04c418e8ae50f2e0a4c59741318a32137c4de886d203a169c37a8131051a0a4c95f824501ba2b6c3cb8adc848b2c2c3cb8b088263146426f839905a219bc2d386f504ce2ab41938dc902620a8c56385530681027e28c84df137a21b43f185a70e02027c5728d6b152d027e28c84df137a21b43f185a70dea09141468d6b013e037454742458a32137c4de886d048a2a42152c6ed06da50aa134c57d1bcd02ae3d58524814b00bc1cc8519002602ac052806109be099c2d389bd05a21c04435866f11821e5c183906f156504ee0e588a2814b02ac3ab8203005e1464009806104ce1e5c09d816d0faa09a416780a484d31464134847f0bfe1dc2134c5ff17a104ee28c806109be26f443687e30bfe038c07f8569151d02ae29d802f0a32004c055813b00c2137c2d3870116621124597419786de51640cb413b805e) (q (ReplayFast.packedGroup 6 0x1840d4886d203a0f8c0fc93f080bf00a40c7851b0aae1e340ee8b0d061e2be419385d700c206a426f886d282e407437a93f115921b6430b805f04e21d3a0eec18f0f1a00a428d839503ba2c841468ae30616196426f82d1159619bc30b931083bb0e543c680290a360ee42eb80610352137c436901d051a4fc436c8063279e2bdc30b81e6831f063c597818f077205940d9c30b03c1063e0d981dd031e2bea0f3c48900bd063e28d81e7035221b480e828d031e4fc45668ae50c6a1ac20f3c30b051a2b920d9c78d0365059629c839306de146c18f8164836706cc1c9836f0a360c7c2fb8db308a6209441586350b5e23044268b0d0a763dbc8e280c30abe19bc2ed86210d8e11f436186e30c2a226c4ef8502836707741c9851b00520c7c2fb84331b66114c412882b118221340d9831f0726079c55482c916cd079e28d85f7105621340d4806100523b842f4864709da11f40efc54f084e05ac23941b38b5e146c29d877f238a157c06186c70dc6227c447828d0365077658781dd063e0dbc969882b109a146c0d4830b03be327c29d80c31935077e1468c6f0a76030c63341dd8f1a2c720ecc0f121f50196032884b0f01019629f806483af23143f6857e8227044c02041cf824a3d4201ac38f0a664b1c01a41cb86b602ce15380b283871dbc93c41498c22073c116413b8762428c95483c10f09044e1d681f3065a01a49c34103a71a1742074c1cb20721ebc0a482f881c73c0c3b440af870a04ea014c0210f0e00bc5ad802f0052004c03080af164e146c0d488770f8217dc59b4029815e008408180e302260e1c3ac8de701d21c3c2b380291c2e09d40f0411380421e1c08941ab82da0c6c1548244822702bc0718103004200bc009806127ba06a44368877203a1f04332811316b6063e28d93b082271e340898635009a15540b6838b0636410c15481c28227044c66a82911931044e01e83951601038e07182a302060e1c01080130e1e055c2b3832700f605048978023250e1b9c0ef40e98f1a0082071d24701c61e2c01040e3804200bc00987910226063c009802f0042044c3c881a910d6406407480e317d20c4c5fe40e3835221ac80c8021005e381c07141138f22044a0c7c51b27e64fbc0e08cd68227350c6848cd3098634ea081c0af27ed03a66018fb91a19038e7dc80c9194d00a619382a302de03a42a882391e3e1b9c01440af8f2200860178b5d0042004c030802f164e009e26f853b073e1c0401384ef282d008601081d9015e1d5c0718533071e0b840818113014a0a92089c021015e076401780e305c2040c089818f28520e6426f81a905a221dc33987c1062a0a4c64c828b18c9063e1cc84df0a7633541b4832105b2002a089c02f166d040e26f802f166e0e6408181d70226195c2d382d10dea19cc5f180dd1799044e09282671ea219cc13584591965040e0178b1503822ae2071c1dd09be07640578021005e038c1d7810307120a8c19380a5031e2ed437d869b0b4d040e0178bb503ce06a2071c1ab03d6038c07f81030a3a2e040928f510ce609ac22c820c8207040c13381a902262fca0f5c1eb0a3a2e045d581c1174507ae081826717e617745f441dd83b202bc010802f0026350468482c5176e0e6414b837305222ffc6698cb513e20e2415183270df507663cd80ae83af300416c8266835730045dc851d04cd04c68248056815f4f740d5802f0042004c03084df035221ac43688c1203a0dc4057813103ae2cbc67a81dd19c1075e01781a910ee1f04436901d10d6230426f81d7030207646868cb70b4e0c5437a8c4101ba335a0ecc02f035221ac46084df10da407443b87c103ae06040b7805703ba31e46538017005e19920ebc53b1a16351c1cc836f0b4e002c9f883150dea0c6436c81eb19a904c6057819d035502be009802f004206ac03081a910d623041b8886d203a1f8c26f80af03ae04c467081dd19e5075e5dd8d0d241634fa098d01d0fc605bc0ec818100ae07745d58131194e31e415187d5070a001c0eb41d99a162ee418182db03b24fc466a8c8903f31b6403140af802600bc0108061035221ac460837110da40743f180af175233d467984ff105e200c0c080a918e618d482d8ca0815f00bc0108013035601845ad802f035221b480e886b118205bc5ac818100ae02bc1be810b1736005c5d041aba7ba06ac17041dd87324ec434e82d08357099c0178ab8804350a4010402786e2049c18440218f2e00840178b5c804306ac010802f0026098c013806109be06a4436901d16b6169c37a83990a7600bc1b793f100161b6418c81dd03d70e1c1dc816d075e0a8c6e4806324264d2416a81eb058608eca13402784c60e641dc802f0026009c26f82670352169c1688c0310da1bd4380866f06de40745f5803f27e20c9c31a86d9179a167428893e4804f0e6429d8d4317fe0dbc1808cf1064e34ec27082b9004e21ac9af8cb4835700bc0d587a31a1d07a646387bb206506ae010802f0026018413381ab033a2cda0b0c4df035221bc3ef886b10b24d9c37a86fd255215dc08e8841048646c40b041ab8f462fca010cbb5002600bc0d58797060600845db8bbd02062eec29c84df03520e642d3803f10da002c3808635203a0c845d48769171e2e8c36c93690a222e841468b9a80430c0c0f481a910da21dc3f1901d0f82) (ReplayFast.packedGroup 6 0x13bc43587b109da1bd423e814b074e0a8c01d808d037217e4943807b1782093c0a081b32782040423a414b8192145c28d879b0f2235540978cfa8263017c00c806d002606643d1879105460e9c014879b0662137c1be84b3026206a40ca886b10da3204460814b03662e1485a8b8283670a8c1988f1f074e0df40b68e671e4601a40de414b835221b480e81dd0296303402b8be0829706a4436901d10d6230485a897d17ba052c9ec419980be006403680130f361e443d181b309be04c40cc41dd980a015c5ed41b397de009c606403b81fe0e8429c84b30192049427782cd0f620c6437a92a91d9a428a017c433005d004e03081b300be01b400c803b00261e7403683a10f26152c24486e1036a3044067866c80771e441d0803b036b1364009853d0c8e4f54065848508cd010e23e83c304f900ee3cd86e10f22155c3cd80130fb2003c1d0853d182215749fd80cf10d6047406588c1000200ec02181b504ba08c41bc822f060d06d6a1d8ae48367017c03680190366004c0da83430c9906d600981b50f3604c42e6866f036f152c34f41b58f222b120d9c79b0f2204c40d9941900f22b020d9cc0d181213840ccc079158906566058079181d063e04e802c831b146c28b8d508263146c28b8c0680db2be400c805f0f222abc036813109c22c0a098c51b287604c20bdc267161904c629e851b0aba21ac80c8b0d074a505c99f86f5023a023457d406d8a7a1e6c1988cbf026240642588ca5074e01b20bcc2d11e2e3042098c86b03b9010e0678329011a17cc38d929d225a18bc021405fa48e006602f801902f21e6c585819d02622a4a0bcc79100bd05860c381e082632c0c0ef8b0c80bf006402f8afc823707ec019410b8daa0aba02cc199162d006602c801900be1e4458840ab833a2c4202cc01900be2c4402c80ab033a0c2c26f8b21283e01e458e40ab80be0064588879b0032017c5888059033a02ac1478ae281d7042c11540ab804233745d28c6b01d602aa085c0730335016600c805f0f462c4200cc0190f220162076caa518ba2d8a058cb77154a06645b14095978206a4093886b10da216480e872d153e2d8c576882f16c9016600c805f0aae06bc2aa83b70eb206540078029070e05bc77084270a6203047338513021a02540b5849f0b121b9c336909308c2079416a8333159d006600c805f01621e6c0588a9900b200a2058c0b10052042c9fb8ee1023603b403084df074600a4a1182d10cde04c20a5c3a309be146c168867526ce1bdc36c86dd242603fc0b041318aa61a7a08dc0b1021606cc1d184df16822cfc28d818c821702c45a140ed8bd2063a058c19d01da042c00787a30161042e03084df01da0e8c014810b283e0e8c0c68aa48217154c5e081b481db067455440b1954a2a9c54881310301025e5528aa700ae2a42022c7e3203a01146aa80c7192d011628e837b03321dac647863d1aa50066010805f008a006404b923b0216018400c923b0a3a21d443687e301620ddc0bc810716cd02c600c923b10ea21b43f1855302de1d5c57b8b67016203b2085c06110ea21b43f186c516f5025e2138553086614740b3816f0eaa14ec1d1814b02161d7c3ab852f0236144c16893670aba124c33a867310da497c3f1885502f61bdc0db810702ee4c1425780970b6a0fbc40541b788aa2bb20bdc30b1921042e1d1853b0a3a05d403084df05a24d9c2ae86730e0221b43f1871306fa21543f1817b18ba042c67c417b9aa2325467f8107053e018a0a5c3a30a761474055817b0237155c3cd81b68033003c00c800f0a3a0e8c08d8aed09c20b443398af282370e8c29d851d06ee046c168855d0ce621b43a18b628237138408d40eb801e14ec075814b03322bb20a5c3a30a7614740a5817b8aba0b4443686730fc6031c5b1414b874614ec26c93d50236121437f411b851e2d8a075c51d07462ddc33e818c808b05d4022814b01d601840fc817b0912147464b84df07ba196443687e310aa355424a810702ee12bc05486ba808b154c0b7811b008907e603083a30aa6147426f81b585a219bc34f40eb8aa605d40b78241008a01840758b7b02f7510c5b340eb82de05d42a98241008a02ae030802b09be0e8c3aa823106ee14740b3887505a24d9c01f886b10da21dc33a87010c8220743f181b5015603ac0bc402b80c2353443a886d00562d920a5c05f02961e8c5a1414b8a7605bc0ba8553001e011421985d7068605ec57a814b033231d20a5c37b074614ec3aa86970a3a059c9ea82d126ce157401f86750cee1be4436901d036a1da42d7814a82f705bc0ba8553001e011429d834303f20ddc28e93d502f615720fcc7a31681077e29d8198838f145c58140598f2e0f4c0f040458a5e0e241ab926700b2071c0229134814b2d9c1b88b2880bf017c01480a503be2be422a829315c107ae415884d03cf030c58141df8522017a052c05f014a146c1488af905262b84185816503522bec43685ab00c5029602f82911615017e02f83b903be079c5bb8b1d014a07820f3c7970f1a0c3c0148b1f16f6175c03086e1035221ac2a98489084e14e4460857b0efd077e02f81e716ee077c58e41e78f2e2cc40f3878d16f5079e29d802706164f4c80f882b109a030c5b241df877200a422a81e083bb030c65d418f8912077a02fc18f00be2c2428d8b1d0bae)))) (q (q (ReplayFast.packedGroup 6 0x42c0e3813f00c22c0c04b8b0d074a13841688173282d04fe0e3809702f5042e08580290296018409f814507422d8c27093670b9a05ce60893fb02cb1bd41dd413f874214f46d288c90fe20644067813f0a2e01840658b46827f14f41d08da511921fc40c8813f00f211f426c80cf087a01820a5c10b0232099c0a2c51716c5046633981ce8217025c590810b022b2dec3658b6682171e6c9234097812e1f3c00c93370051025e04b810a8203145c19a849509b60d6204bc78d012e1f3c01493370f22078204bc1190f9e045418580970a72137c0b2810116522c0c19f8ad482331f3c3c3800f1a9a0c2c29c811506d20ac437080290642002c1ca8119161505063658aec822b0454007878d0f223fdc0f04133968204c63658b3882330edc3ac838b1cce08d43e180b2822b1e4403087871682025c59c410b8f224fda080c321072a0c1207dc517178503ae1c581aa81bf1a4423740d982de1202009c2b10025034e07d810a816716b408a40b181161b7a024c53d116622f480c88c1109a333c99f8cb125de157c067811d0091027e54693771561025e2ba8334812b3eb47fd84b71fe1024e1b887e70cd5012633786f5095901160b9809e804f04645a9400d801a155c0d68027056204b4009404389be0a52015c5570bf9009e01387a300520034923804900560034021806109be049402280930a36099c3bb81a928760ce4435886d165e216480e87910ed2354c36c80948127063413387911ab10116021806109be012400680450a36099c3bb81a928760ce4435886d10b2407402b87690db2049404987910bf2323c0c181bc81271e4463b4045808a010c030804900561b8409284df0562004c1d4838702da003413381a9287621ac42c809305461e448cc8d55019a025639682330bf1024e3c88d0080870114024853d00560ac400987910116024c0c68b2f073a048c258943b07b61fc426c8042812714f4049851b012a025c63b8c750186109c2a5930b10d5025e28d853d00ae511c80e8255166502561ce81b52875024e3708b310cfa50ea024c557001a06b40068ac1005601240068791155a436c02b88bd010b21342184049801a2b0a022c00d247d00ae3cd80278aae00340d640238196152c21386e8801b00a415880131e820ac40098557001a008c3c88157035e064c770860c8047008c0ce848f0dda1ea2011c327054605bc1d981af06fa466406690f70bf100361588013266e0ac40098557005606742988ee10f521bb4a1584550cb6024c2ab802b033a1ea4298942b0cb618d400680bd0dda3b8402484b30562004c1d9933503960114199824b004619e472d81f502fe009c89889f0804f19bc26f8531045617d48af847d09da21c43de86ad165e009c5bc4045808a0cd45a3404590d623040cc402b8aae01240d7879b0aae06bc1588013025a2f040d4886d203a14e42598097010a00ac022870128862ca2049c0d901be092c124833303c50036158801301ca0ac400983b30aae00340ce85311dc24cd43d4942b08aa196c049874b06661d2483989f11d0a387a049c6ed070e092c04981f501064bda049c1e303863a4c059400d80920ac40098557035e04b43cd800d0dea02165e081a910da407429c80b1012a2cc402b8ae4801b0ac400980490aae06bc096879b012602a40808bc1035221b480e87e306620df426f8539076605bc006861b01a61d3c77286d90dce07740428083040a466402081f7050a19bc075802705a20ce40a5809681d740745e08b7b008a4f645ce40d38f360cc41be812d0e7a034c20680850106101c102845d23324a42069c61b06620df497b81450946376c0fa800703a2081401682ad0221024e5e081a9032a21b2006c1af06620032024c2b1002603940a080490e5e1cc439382b1002601840648557035e1e6c198837d06160ecc92b81390266024c06990d30945034e15880130766074c069858080930ac400980e50aae0ac40098061019206bc3cd833106fa470418583b324ae04e40998049012603ac3a786070c22077a075c79b06621cec098819b03ee0d840234093a556065c0dc835b047a04c49a2804701264b440ec82d28127024c983404980c20ac400983b324ae04cc09c8557019206bc198837d0e7a1d1c0dc80eb03ee079404480492171079603082b100260ecc2ab80c9035e0cc48e08ddb03bf0104069c0d306c106e6955819706b64d220a0c5570562004c03080c9035e0cc41be83b302de139c0dc861b03be036406f8141010a04ac102911b23321c9c932858083bf032c03041dd876605bc2518145000e420408841b980c2139c2ab82b1002603240d7833106fa153c18583b303721c9c397822301ca0ecc92b81390266065c1f3841883730394273911b23820ecc92b81392556065c1ad823d07ce100c1ae8418832f065c95541b39f5612fc7f6400d896600344f8402b80562bd20cad01d0fc6507c0ca809683332b341b88ade828b07dc304822a801b00341be83b3033a0bdc9a5835b02890506197837d0f9205020cac4ff26ae2bd20a0c0df01b20ecc0b7822d028208aa0a5d1fd1651050613981d103f904c60699328820308ec21540c9876617a4770812b266a1302036c5890b0a1c9202fc2fd1ec500ee0ee8c068027004c26f805f06fa12cc036801900520cc43cd81310742049440680c92032) (q (ReplayFast.packedGroup 6 0x2d8c0f0852101c503ee3c7807881bf1e5403c407780f201dc06ac78f16f101de03c87a516c64ddc58e8b3f01aa2bcc56d81e100ee116459740d5870a03542e88103104a168c58440d5874a150c18c8f31118a1fb40eb877d267e2c241748067165d01a619282a3075e05bc1c280631e463c7c37380690236091a05fc4dd017d031629f81e92541030e06985128053138c2458028817f0c8408486bc809b18d40218079009a18f40068383078902f6243852b0c3e11e205cc52b2481017e05c805f02ba056c7ab40b99ebe3e7c0ac8f82809b01343cf8059008618fc03c40ab815602de3cd800c81570204024853700ad029603c800d0c760162051c827105240743ef816301fe399c01b80590fee003204ec1d30799026e00681ef007d025e31d81ee812308540944005800a33f2042c005090502060028b2c80fb00145834079800a2dc2037c005167901660028b5680af00145b0404f800a2afa024c0051635010e0028af0807f0014551403b800a2b6201ac00516e900be0028b4a8053150c2e9401b80364e0c014802f057e0e2c01a401b80360eb41c5823502da16cc9c181f3065a1a9c0e4401b857e006c01ac37f01ca0692014c6852705006e15f809d046a006c001825b009e0312001c6350ca6000c014401ba7060afc0f98235013a006c9bd911526da0d340e6883b0b76089a017c2352732410a015c5bb107500963ad875d0081008e0028b3d15e20a345834021800a2c6c9e68b72802706fc585400f8a8e144a006cb73000b0034002400b90c6008a002c0050016009429d800f00b1002e005800f0f362c7a002c00f000a2a52007c0210026003c012867d26ee137c185802b05b61e8c59c402ba6ee4c743f488bf1006050431e8b628043004c00284e1153d004e012853b002600140078021004b003c00280970c7100860108a9e804705bc1d6823506fe416c1b380bf01720aa409588310059008600283cf154d004e28e872b0ab9003e3cd800ba7ee001604b80210026002c7a08005001a003c2708b16801f003c009800b07660014006809716422c7458b83990a2e0b4433780e5052641b4571400f8016001400680aa8017002c002800d15622c5c1d2851709c21ddc9fd8c11030a00d4a0b400b800a003404b8b20800b025c010800b002600141dc802a8017008c00283690642025c0108013001614ec18a8f6f104e20ac337901d109a030c017800f004a00ec072929c804b0014017800d012e00840098557004a4eda017c00b0a76001418a882b109a030c41288c10046025c010801300c220240178097014900be23e8abb168e109c4f880e503aa0f92005c097022a002c011802f0026025c010800d004900be04b8ac4804b4ed4012400b800a0da4190809700c2010c29c81010a2e1b2c08480c301f6002c43786d90fbe0e4c0b1811d15be2dec04b802100260bec017864b0cb601a43e9402f812e2cca011c00503160202002c0050f460014037802f09b2137c270806106160674011851b16c6050455d804900ad008e002802f033a008c9ea402f800a01bc04b8021002600bc365837516c600fc31a863d05c60502017c005033a01e40378097004214c40b684270046000404280610a964094017407980f20012017c07d074a05a429d8755005e004c132925f27f60b4460886250136109409080d4810b0014037807904ce01f628b8b468047025c010842700de14c4009848503aa01f4030802309ce142c3ab860b158501f6002806f00f2099c3cd86e080f31e6c561403582ca0182015cf41248d00160988004804b153c1d9838f0eae14c40b6842700ba27c406f84d10a2602f409c807d0d9e02dc24c8f490b860442002c00500de009429d801316462ce42708079018500960028ab516460a7459c4005800a004c0159246800b01bc0dd8b23001a025c0108013010a2ce407d86d916820f4401a82fb0cb6192c0348acf03e600141968113004a10fa042cb3900de145c1338ab480df042c037407990de1f7c8f480a280df025c0a38b42800b0cb400283e525f900ae9da8060805308d41d685b300de08d41d685b3209a08041fa809104b500660978b228027004c03c802b0a7600a400c8a93263a1f8c43681e680f3004c0ce802b0a7600a400c8afd03d60c52015c029012e2c32014c097004202141d1853b002600642138029091200ac0ce879d0266018403c931d0fc223043bf866f22d904ce009802b033a00a43ce801905ca01e655386cb153d00ae0148085074614ec00980190f2e01e4030802b056e4f5203cc01300521e5c04283a30a76006426f802b82661b8417a4029810a14ec009801900560674014931d0fc21f8c460886d03021b92014d41f154a00a454f402b810a0e8c29d80130032051428b84e1005601e459f414596c604fe1488b38810b004c00c808502171b2c080c09716cd03ee0848100810b021404b8146810b004c00c808501f6025c55484351685021604280970042004c5bd80610eae01745a840858026006429c809716862d9c1ca851700570da4330402989c201e2009c02900262ac455d8029010a1b2c0158ac28053042c0428029027e0e940a28061074a1b840bc834327a905163708776827f025c5b38b7b00261b2c59040fb812e147407d410b8056021604b90db02162b045578ac51b4a0214464410b801a) (ReplayFast.packedGroup 6 0x4a1c36c86e700ca402470b88b30086013a019c00900de00d41cc80330042002c0028057070e06b42eb8061006e1b64376800d0a420dbc3b48023007622e442b8186806f00240378035073200cc010800500c6008a019c021000a0c9c151800b070e05b41d69199019a4d240108005064e002c1c382a305aa001c02b804501620eb4125806108a204dc0ff84dd092a047402783fd00650026005819d009e00dc0308047006a008400287150116023403e811d267e1fc446492f10011011e0058021000a0c8c151838702da07c43c98721103e15341e5825300d204ec09e813500fa3e2402d80ec808704942a0901910b24f0c8198ea300f900de005819d009e04942a084b300420014191838700ae1e4401a83a5267e0b043f687f10dea407446481bd24261b6400480210f36003402b85211b4a4f6403e812d00850016002804700c100160028443006d011e024804700ad01263c88036808f1374023800d010200dc037878d00d20a4c021804900b209bc3fb40498102002c037831f008e00341b7812701aa030405183bc806f00d40248047001a002c040819d009e015c290812f00c2048c8358f510fda19bc80e803700860de495f93d90ed6016436c81b7009900de005819d009e020483587f11192008401b812d00fa36940044049806a011c006806f06de00dc04082dd009e012441288c106e2026a024c047001a01bc2fb8080808f02043c3879b00de00d40238701024e031402b4047813606b201bc54301390086035806f0092015c0108069098603ea010c06b00de01241908369006e00d41cc83bd01ce00dc01a804700d601bc1cc80b7104a209c460901d0efe02ac010866f00fa00144f880e501b20a841a94037806e209c80e8787004100de035806f006e01ac073800b016e01bc024832106d24b4c04080eb007502de035806f00920da419080c900c21f6c02780c7006a0e6405b83bd10521f7c02b810909ba13ea064c06b0191039e03581ac818f010c035806f05261e3403440b780d6008a055cda525e20276023804e80d71e8c03480ab0656002c0ce804f0f221e6c01a8543004222cc460935f00d500be04e8b350f4a00ba04ec02f0f1e02745a840a5864a0aca04ec09d00d21e84017409d95a202dc0638a9b013a00bc8298599156d027604e80e70fc2209445982931cc62d3c574831909fe47247db80a905760292073c27f005d031e05b802f090e08a481440b7813a1a5c1cc8b4f168a0dbc6ef88bf20a641043e0801b077a0c7c59240a581d22c4a04ec799005d02160ed8ace80cb18bc369403f9efa3e6c7d080851f39002e0d7940f001602740d3803f00921e4401a80690102026c096807d0ce6019402b403f834e002c040803f016e4d6c3f08819000a018407380c6801706bc04e81a7007e1e4419587a3006a01a4023879b001a04044628da500fa15e4024810503de18d400580a482031f8c798935b009103b6147804281ab0e4c1cf806f018f1e4401a409da81e01a4021803f018e08fc00640478a7e026a01cc38702da0a8c1d881f10e42207c01c83110bde0354317807b0412011c04e82d481c7009408840dd8a56109c00740d584ea00e2064c0050359026e002806080ff001404d819300fd026e002857308e901fe2b885731ca501761c5939e800b01fc037805d001a001402484c300ad01fe02e800d033a00fc002804926ee015a035cda500f9017611f819d00ba27c403e80e300dd01760028049023a015c084819d00de1e1c01a839906421d5c01e88290fbe057c0b1807f09b200ec017861b00ba01ac20c4037852201f2002c037000a01bc034809b0191031e41788bd0f7e031c02b40c98526010a002c78d0009026e002878d000a1e440d780051cea067403780dd00f900de3c88005800a067401f83310f3600343d1806900ae041c04d8ed90c6a18f436c80430c0600ea004c7a300d1001606a89f1035e4ed4064813900de020418f800501da00dc3598043001203fe1498068801303540d7806f019201649da8081063e00144f8813901da00dc3598043001203ee3cb800c80130dac00483bc806f01641c38189006e1454006836f077a209c80e876b257e18d4821804281db05fc7df81ec81ab01bc03e80d501c71e5c06e40d581aa003206ec29100d1035602b852106de175c04085f7104e40743b58635063e114c36c828d0076144402140798b2a3f5203bc4b5096e3eca034c07900d21e645bb406980ee2b0403c8069033e2a92034c0e3167e01a441387e324162d8a034c07901aa038c59f836f07320ef414380e3167e0dbc1cc83bd063201dc5608079007a2c7456d819f0bae2a94030853f00d21bd43be88c511823cc42948af280d30a8c1d790a301ba07ec0f080691e3e009203bc077167e038e3d2807881bf126c08b407781be2ddc03b84c316c5037e3cc807880ef2c7403c80df00ee0474092806109ca478206fcb2f00f2035403c879916ee037c2318b3e80ef037c59f832700ed037e07180df16f20e942a1807901da03ec0d18aa481f701e43cc8b772336041c5b140ed8246049459785bd00c1038e08e80df16f24cfc3f687e300f21e645bb81a301d901de07d8b79267e1fb480e885500f20ee43cc80e316ee018403b8aa5070e2b6c5b184590a420582071c3b9054601e43cc8b7700ee0dbc552808b15b6))) (q (ReplayFast.packedGroup 6 0x5400e849b01e603c4010820b00ca001c01888a2804300142a285f109ad0026004800f8f420012004c005000607dc0f9852d02da00240078021004a1c9403685970a8e010a012c005071614b40b687590a92030c18d4021800a067c00181f3001e050c00481f703ea012401086190f1e46f4931400da37a0032010c0050a1e14240018799071608d445190430b8e084c10886290cc600d422580b70041003e0028009000607dc3cc81f50cf60e2c11a84e50e12003c012802b005a410c2e386eb23fd00b60028003001213940fb800f0e120e2c01b800509ca201c3978076804b07dc01288630fba17140688076805700142a2838b0a5a05b428984d101be1864a1c400f83ea19ec1c58219042202244518681100e0132004c005001213942a2800303ea19ec176802d09361332004c005000607d433d803f001e13a4044814907e200ac3a38008806b017c733400f807e00d4001800f00d601c62b98004801f001401f8035000607dc3cc838b0a5a05b410c82110e9e228c34085c30182198c0128629001d01ae002819f03e6050c0fb838b046a05b40a4802501ba00340359059005d01ae3e381b10a0900fe001867b071608d4048820f042e228c34080c1007e201c03b403f800a02ec0354035800a067c00181f3028607d433d838b046a05b4284850b01a60d9c13c80a701ea50e4733803f006a024410b809c80d715bc0044035800a01640068219094e0222001c059006a000c039806b000a1cbc2b982bc80070014039807100b200d4001838b046a067c03c80d70fd603d40594079800a1514006925d0ae6126c03c4073800a067c001804900c20254039807d025e12ac1d29019104a2c8c01e8b0e80fb01cc59081c1168501ce5598ac5156a024c5584071800a016401a80710ae601cc3a4802080e70014733838b007e50e2038c0050092000c19b8059006a0e2c11a819f00e246f412c821d001501c6002848b000a0124001833700b200d41c58235033e46f412c90431206087403b405f800a08d402f80c12105017e00284e9071602ec02a80c104c101662b88004806b00142b8802f0092000c01a80850cf60c6417680830c3600b4112804d00b2399c44c4059800a001c0b680f501ba2262026c4a7000900d600280030716067c02f867b006a45dc03980f1011250e4733848b00fa00fe40388990d0100d601a87eb000a00d402f867b093605f42b99020806f11dc2224035800a067c001814300c208d401f805f0cf601141c58035043608843d088a30d020304026883b00da00dc002857300b101360028285242e122c4038412807f0ed49b54035800a017c33d8003008a00fc90b848b00c2067c0a1804d02da01b430d82250826001c01a808c807f0014030819f028601342a3838b0a5a05b472282850b3e01b434586910d0a20ec021868108ca087c077803e80bf001400180490716067c2968337011e427c953848b00e24084030804d01de1cbc01f405980b21aac034402b8ade0012001c0050f320e2c0568e67003608d41d6800326c200ac1414003800a14b40568e6700360174001805f010d000e0568e670172006c8158005071608d40cf94391cce02d4001825a8177001427487c68173001404ec0090ade01da001c01b075a08d435b800305060a0404e883b08d6171400440ad846a0e2c05680bb277101de03b8004815b0eb41c5816d015a0e2c0b68065075a0d7c8938733062d02de002852d02da111c17340b1a1060012056c065224e0d7c18640ab846a413c821406b80d60012051c7470e92003204ed0f30596096203ec61b0825018e0cf84e301960384072819300c6027403e8479017a014427540a1892a13742ec409d8936104204dc39f0ef5026600280a3008a2d6c04c8b2701422cdc04d8ab90a86012454e849716a5026604e8b1501422cdc0248a9d0136026455c40a1800a0284051c78f16b9028604e8b15008a2d6c1b7800501362ae40568b2705460c9c05088c11e9a4bbc1d68b010f4219cc03440a1813a2c540228b5b01362ae41b780ad164e2d4c290832705460ee445987690db22b4c22c8d91284d027604e804516b5027604e8b3709862d4a04ec00503462a749bb8b528137026c04a8b5c8137011400281a1166e026c593819f153a2d6c16d8b1515a60294575829300d24da49fa409b800a068459b819f153a0c7c1c982c916a502563c78004811b01b408f4081833e001203ec487017101e6266872f001501de2b9802080df1514050841080d715cc0054065846a0eb43ea827a80c7109c243916d05360bc202fc3ad046a47ea02dc54509ca503202cc095036612e425a8fa480af05fc006403582fa037401a8592809f08a40d2404d8b1a01347e984bf1fb1013625b80788093068c00240478a8e001201cd0191b32033c2cf4037807200da015c6af005501163cc8004808700942c5403b8016002427183ea807301dc7d784bf200900de7d38ff309723fd201ac49d039100ce2958004801b00cc006805e8067017c136814f02a63d62011c5eb0011008620e802e801b05340aa81511eb9002e20d802e8013105c0174005801200140058021070e05b419380330eb207c40ab8567007201ec006810f021a44bc02d826900450036010800b000a015c193800900661e1c01c8061001a1484387816d070e07c403782a32426) (q (ReplayFast.packedGroup 6 0x26403483e10002020454c8003118a42d41b88afd164601145a0863b012e102c0828039002e2c42001c00f008e001404c800d000e00040408a990a4e059c1f0800b0022004c030853f00121d54034901d0b6e2d043ab8513083e204c24a8b388003003c00683e1000a004c03080110ee6001c04c8069156a01040d28003101a049402287ed0a6a407457e840f002e0002005c509002601c400580f90095002e023800f0a12004c030807100b200340088773000e001404c800b167213748548471019e19bc7ed8ab50102036c4f8936d225a45c408f82b50531002e02c8071001600ec002835100aa028a009c07100b2003400880070026126c0178025156a42a40c9816b1d361cbc3784013802a004c0068011000e00bc0128405156a00a403f86f5164619bc04d4015808e133a009c00f11921fc4462901d001a00440038005013201a408e933f156a020454c85b700b50046003800d00b9001e02283b9002610e4007800700220dbc034800501321fdc4599019117e1f04009800f077201a455d8a9f072e3ee401e901f00c2012458b808b1651004e003805f001e01a4002809900221fdc45f87c1117a1efc003817509ea4d6c0098b29004e029456a4013801e01a4002809900221fdc45f87c1052613d41488ae3161e2b2c00d8af880232d94003c00f00d2001404c801124161fa445f87f70fc6209c14984f5000e2bd2008c011001e01a40028099154e1fdc45f87c10c6e0a4c80f8291151e2a4454b801b1525004604a80130102005400c800f00d2001404c87f7117e1f041b78293203e2ab4008802c8033003c034800501321fdc45990191f72006401740158102004c0b68ac3005e005400cc02500c100560078069017e4a340928293163e2cc429a8af5002e2c2a009c00f000a02640348b7b0fee22fc3e0829305222b7c57b8b0d00361c12008c0051556006c559400780262cc400d8adc800b025400280530772001c00881a4800f003c003800500a60084034829300a60e645568ae300321102008c007002a003c02983b903c2011c0228427070e3b840b68033003a004424d817101ee178c16b84048023011c008842702fa11ca00ec00f084e3b84019817f021a02c4021817d22524c02003c005002a014c1dc8033000e00440d28e67018200040268ee1021a007c8e0803e800f00140108015000e003c0348053004a00b2003c00500a60ee40274005808e005402c803302de109c00285e30932126c00e80e102d600d40034021808a014c010801501022d9c554920b0c721f8c2eb882709ea2cca010c02316ce0084446805280430f4c5bd800f0182014c03484c316422b7c0578291161900560298061002a2d9c0108ac5004600c455483d300a22dec31a802b11661722018c01516ce014c1dc8061004210e2011c00f00a601a41498af68043014c0408aa901420f540588031015218d4205804516f5005600780230102014c0348045002a00841488a92802b003c02980690522018400a863500422c2c1638b02802b00c400a83d50152008401b8b02804701840328abb008a003c0298057155a0e640348ac306de0a445578023077a0c7c559806300ce027a011c00f00d2014c1488aaf104a209c460802306e2018c546406580a60ee40d2800f00a601a400c829311660184032806b07a6014431a801d019e3f6c3398b030b922c2a035c00f00d204645704065801e01840298069052604bc0318ac715ca2bb405f845915c5018e0b680c1000202bc00b8acc80bf020454f4057801e03fa027c011009d014e007800d008a2d0402f8061012a2d0c034805715fa19cc85a8063118a2ad43f1808100a62a6202bc00f00ae00340228b4100d201940b7808115322ce432e8107002e07bc31e8ae680cb015c0068045012a2d0c55a8019159e22cc22c871c80c7017c030800d012a073c5a1405f801a02545a1802f00be009455a405f800a00ba02bc00d00ae017604a8b4280af00bc0068b2300ae2ad40408005153201841b888c50046016e0228b4080af1dcc012800300c1014e62e8b38806f137401b40518022417a026c0111319010e0089218808301041d283971685010655a8399158900e601c8098800f001c2138011008e11cc019800b0076179c2df80430082403c22f404b808e36342394049827e2c0a021c051031d00961d28024806b012c01a403f818200cc02086eb085100ee20a802e8073071454c4037892a041c0bb852305fd00d68e880b0806300cc0089240805b0a44557400580c60012015c039000900a602d8004804b00a40024023894a0012010c599000900762cf8004803309fc002401588f20012008c487000900363d28004801315ac00240078b260012001c01916850006002852d02da067c11a838b0092000c0048007001a4a9c00a94391cce017430c801d075a16cc10082a901c60d9c285917901fa3e54000801110c5000600284e900010076002820b066e050c2c280570ade0fcc0114015800a0024024819f071608d48de825900a602aa008c5bb0b861d3a006c011000a000c03a807b009200240ff83370716067ca1c85710019001e0028009000601241c5819f0a5a001ca1c8e6700ba04a400a81ff00f60cdc272800c802b001430c839b0936082c03785850bd615bc01d4007800e0e2c11a80b2800f0024001838b02da) (ReplayFast.packedGroup 0 0xbc007801300c200340088007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39458 : (runProg 6 (evenMask 217) (s39458,get4 s39458 0) p39458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h36 h64 h72 h76 h80 h99 h103 h106 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7809,(R u1 Z3 1)⟩,⟨Z980,Z4462,Z980,Z980⟩,⟨Z1856,Z5281,Z1856,Z1856⟩,⟨(R u124 Z2659 124),Z6152,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3773,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R Z1195 u88 88),Z4713,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R Z5466 u36 36) u106 106),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨Z2820,Z6390,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4008 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1400,(R (R Z4817 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z5707,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,(R Z6588 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z710 80),Z4248,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1529 93),Z5064,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z5992,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,(R Z4527 u106 106),Z1035,Z1035⟩,⟨(R u45 Z1879 45),(R (R Z5353 u20 20) u36 36),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),Z6204,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R (R Z4762 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2140,Z5523,Z2140,Z2140⟩,⟨(R u24 Z2847 24),Z6432,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4032 u8 8) u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u12 Z1425 12),(R (R Z4837 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),Z5748,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,Z6632,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4286 u20 20) u106 106),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1567 29),Z5106,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2520 113),Z6022,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7347,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z4584 u36 36),Z1095,Z1095⟩,⟨Z1943,(R Z5388 u20 20),Z1943,Z1943⟩,⟨Z2752,Z6252,Z2752,Z2752⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨Z1335,(R (R Z4780 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2210,(R Z5588 u36 36),Z2210,Z2210⟩,⟨(R u128 Z2883 128),Z6516,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4140,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z5803,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3092 124),Z6674,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z883,Z4319,Z883,Z883⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5176 u106 106),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2552 113),(R Z6068 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,Z7540,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,(R Z4658 u106 106),Z1146,Z1146⟩,⟨Z1975,Z5431,Z1975,Z1975⟩,⟨Z2780,Z6352,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z3987 u8 8) u20 20) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1362,(R (R Z4799 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u12 Z2255 12),Z5654,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2968 u60 60),Z6554,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4200,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5934,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3175,Z6771,Z3175,Z3175⟩⟩,⟨⟨Z931,(R Z4384 u36 36),Z931,Z931⟩,⟨(R Z1736 u36 36),Z5221,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2589 49),Z6108,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,Z7742,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3506,Z7835,(R u1 Z8 1)⟩,⟨Z985,Z4467,Z985,Z985⟩,⟨Z1860,(R Z5297 u106 106),Z1860,Z1860⟩,⟨Z2664,Z6164,Z2664,Z2664⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3799,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1199 u88 88),Z4731,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2059 103),Z5477,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2828,Z6408,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1404,(R (R Z4822 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z5719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3028 124),(R Z6596 u99 99),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z722,(R Z4254 u20 20),Z722,Z722⟩,⟨(R u93 Z1533 93),(R Z5076 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z5998,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3292 128),Z7207,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,Z4547,Z1039,Z1039⟩,⟨(R u109 Z1905 109),(R (R Z5363 u20 20) u36 36),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6212,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u93 Z1292 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,(R Z5535 u106 106),Z2152,Z2152⟩,⟨(R u24 Z2856 24),Z6440,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z524,(R (R Z4036 u8 8) u72 72),Z524,Z524⟩,⟨Z1444,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1444,Z1444⟩,⟨(R u45 Z2339 45),(R (R Z5772 u36 36) u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3080 124),Z6640,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4294 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5129,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6036,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3314 128),(R Z7365 u99 99),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),Z4600,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1954,(R (R Z5401 u20 20) u106 106),Z1954,Z1954⟩,⟨Z2764,Z6268,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u72 72),Z3885,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1347,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1347,Z1347⟩,⟨Z2225,Z5599,Z2225,Z2225⟩,⟨(R u49 Z2907 49),Z6528,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z564,Z4148,Z564,Z564⟩,⟨(R u93 Z1484 93),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z5816,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6682,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4332 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5196 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6076,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3353,Z7544,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1152 24),(R Z4668 u106 106),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2012 103),Z5438,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2784,Z6364,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3992 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1370,Z1370⟩,⟨(R u124 Z2285 124),(R Z5667 u36 36),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2979,Z6562,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4207,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),Z5960,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3181 u64 64),Z6832,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z936,Z4420,Z936,Z936⟩,⟨Z1754,Z5238,Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6120,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7749,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R Z4486 u106 106),Z1018,Z1018⟩,⟨Z1864,(R Z5313 u20 20),Z1864,Z1864⟩,⟨(R u124 Z2669 124),Z6182,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3816,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1210 24),(R (R Z4753 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2082 u72 72),Z5495,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2832 103),(R Z6416 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4022 u8 8) u72 72) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,(R (R Z4827 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z5732 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3033 124),Z6608,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4262 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R Z5082 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6006,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7265,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R Z4553 u36 36),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R (R Z5375 u20 20) u36 36) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),Z6220,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3868,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1307,(R (R Z4771 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2159,(R Z5545 u36 36),Z2159,Z2159⟩,⟨(R u128 Z2868 128),(R Z6498 u99 99),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z550,(R (R Z4047 u8 8) u72 72),Z550,Z550⟩,⟨(R u124 Z1452 124),(R (R Z4847 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2364 109),(R Z5777 u36 36),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6654,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4305 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5146,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,Z7383,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z4616,Z1127,Z1127⟩,⟨Z1964,(R Z5408 u20 20),Z1964,Z1964⟩,⟨Z2772,Z6276,Z2772,Z2772⟩⟩,⟨⟨(R Z321 u8 8),Z3958,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1353,(R (R (R (R Z4789 u8 8) u20 20) u36 36) u72 72),Z1353,Z1353⟩,⟨Z2238,(R Z5616 u36 36),Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6538,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4171,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5848 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3105,Z6694,Z3105,Z3105⟩⟩,⟨⟨Z923,(R Z4342 u106 106),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5204 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6084,Z2575,Z2575⟩,⟨Z3373,Z7625,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1158 24),Z4686,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5444 u36 36),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2789,Z6374,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3999 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z4808 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z5674,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,(R Z6573 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5968,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3209,Z6994,Z3209,Z3209⟩⟩,⟨⟨Z962,(R Z4432 u36 36),Z962,Z962⟩,⟨(R Z1762 u106 106),Z5256,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,(R Z7774 u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z4507,Z1025,Z1025⟩,⟨(R Z1868 u99 99),(R (R Z5330 u20 20) u36 36),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2673,Z6196,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z4757 u8 8) u72 72),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u109 Z2121 109),Z5512,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,Z6424,Z2841,Z2841⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4027 u8 8) u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1413,(R (R Z4832 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z5738,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6616,Z3038,Z3038⟩⟩,⟨⟨Z767,(R (R Z4273 u20 20) u36 36),Z767,Z767⟩,⟨(R u29 Z1557 29),(R Z5092 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6014,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7318,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4568 u36 36),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R (R Z5380 u20 20) u36 36),Z1934,Z1934⟩,⟨Z2742,Z6238,Z2742,Z2742⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨Z1322,(R (R Z4775 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2199,(R Z5568 u106 106),Z2199,Z2199⟩,⟨(R u128 Z2874 128),Z6508,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z556,Z4132,Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z5788 u36 36),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3088 124),Z6662,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4310 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6060,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3331,Z7514,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨(R Z1142 u88 88),(R Z4651 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1971,Z5418,Z1971,Z1971⟩,⟨Z2776,Z6284,Z2776,Z2776⟩⟩,⟨⟨Z340,(R (R Z3982 u8 8) u72 72),Z340,Z340⟩,⟨Z1357,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1357,Z1357⟩,⟨Z2242,Z5624,Z2242,Z2242⟩,⟨Z2946,Z6546,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),Z4186,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1492 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z5871,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6753,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4364,Z927,Z927⟩,⟨Z1730,Z5213,Z1730,Z1730⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,Z7716,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,Z4693,Z1191,Z1191⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5455,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2810 u39 39),Z6382,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4004 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z4813 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R Z5689 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,(R Z6580 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R Z694 u16 16),Z4232,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4900 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z5980,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3232 u64 64),Z7017,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,(R Z4443 u106 106),Z970,Z970⟩,⟨(R (R Z1788 u36 36) u39 39),Z5266,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6144,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7810,(R u1 Z4 1)⟩,⟨Z981,Z4463,Z981,Z981⟩,⟨Z1857,Z5283,Z1857,Z1857⟩,⟨Z2660,Z6154,Z2660,Z2660⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨(R Z1196 u88 88),Z4716,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z5467 u36 36),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨(R u103 Z2821 103),Z6392,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z466,(R (R (R Z4009 u8 8) u36 36) u72 72),Z466,Z466⟩,⟨Z1401,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R Z5711 u36 36),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3019,(R Z6590 u99 99),Z3019,Z3019⟩⟩,⟨⟨(R u80 Z712 80),Z4250,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1530 93),Z5069,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z5993 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3242 128),Z7177,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),Z4530,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5357 u20 20),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2687 49),Z6206,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,Z5526,Z2146,Z2146⟩,⟨(R u24 Z2850 24),Z6434,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4033 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1440,(R (R Z4838 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z5749,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3045,Z6634,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4288 u20 20) u106 106),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),Z5118,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7351,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),(R Z4588 u36 36),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1945,(R Z5389 u20 20),Z1945,Z1945⟩,⟨Z2754,Z6256,Z2754,Z2754⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1341,(R (R Z4782 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2211,Z5592,Z2211,Z2211⟩,⟨(R Z2889 u88 88),Z6518,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z561 u76 76),Z4142,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),Z5805,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3093 124),Z6676,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4320,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5177 u106 106),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3341,Z7541,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R Z4659 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1976,(R Z5433 u36 36),Z1976,Z1976⟩,⟨Z2781,Z6358,Z2781,Z2781⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1364,(R (R Z4800 u8 8) u72 72),Z1364,Z1364⟩,⟨Z2273,(R Z5663 u36 36),Z2273,Z2273⟩,⟨(R Z2970 u60 60),Z6556,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4202,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5954,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3176,Z6772,Z3176,Z3176⟩⟩,⟨⟨Z932,Z4388,Z932,Z932⟩,⟨Z1737,Z5226,Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z6114,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,Z7743,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3519,Z7844,(R u1 Z10 1)⟩,⟨Z986,Z4470,Z986,Z986⟩,⟨Z1861,Z5308,Z1861,Z1861⟩,⟨(R u124 Z2665 124),Z6172,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1200,Z4732,Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z5479,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2829 103),Z6410,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z478,(R (R Z4014 u8 8) u72 72),Z478,Z478⟩,⟨Z1406,(R (R Z4824 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z5721,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3029 124),Z6602,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z724,(R Z4256 u20 20),Z724,Z724⟩,⟨(R u93 Z1534 93),(R Z5077 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6000,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3294 128),Z7240,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),Z4548,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5366 u20 20) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6214,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z255,Z3856,Z255,Z255⟩,⟨(R u93 Z1293 93),(R (R (R Z4768 u8 8) u20 20) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5538,Z2156,Z2156⟩,⟨(R u24 Z2859 24),Z6444,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z525,(R (R Z4042 u8 8) u72 72),Z525,Z525⟩,⟨(R u124 Z1446 124),(R (R Z4843 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),(R (R Z5773 u36 36) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3081 124),Z6644,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4297 u20 20),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1582 93),Z5139,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6038,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,Z7370,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),Z4602,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,(R Z5404 u20 20),Z1956,Z1956⟩,⟨Z2768,Z6270,Z2768,Z2768⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨Z1348,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1348,Z1348⟩,⟨Z2231,(R Z5608 u36 36),Z2231,Z2231⟩,⟨(R u113 Z2921 113),(R Z6533 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4152 u36 36),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5839 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6684,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z920,Z4333,Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5198 u20 20) u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6078,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,Z7552,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1153 24),(R Z4672 u106 106),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 Z2013 103),Z5439,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2785,(R Z6366 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3994 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R (R Z4804 u8 8) u72 72),Z1376,Z1376⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5668 u36 36),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z2983 124),Z6564,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4208,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5962,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R Z3182 u64 64),Z6876,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4422,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1759 u106 106),Z5249,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),Z6126,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R Z4487 u106 106),Z1019,Z1019⟩,⟨(R Z1865 u99 99),(R (R Z5317 u20 20) u36 36),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2670,Z6184,Z2670,Z2670⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u24 Z1216 24),(R (R Z4754 u8 8) u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z6418,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4023 u8 8) u72 72) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R Z5733 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3034 124),Z6610,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4265 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),(R Z5084 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3299 128),Z7285,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R Z4554 u36 36),Z1065,Z1065⟩,⟨Z1924,(R (R Z5376 u20 20) u36 36),Z1924,Z1924⟩,⟨Z2731,Z6222,Z2731,Z2731⟩⟩,⟨⟨(R Z270 u8 8),Z3873,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1310,(R (R Z4772 u8 8) u72 72),Z1310,Z1310⟩,⟨Z2189,(R Z5552 u106 106),Z2189,Z2189⟩,⟨Z2869,(R Z6500 u99 99),Z2869,Z2869⟩⟩,⟨⟨Z551,(R (R Z4048 u8 8) u72 72),Z551,Z551⟩,⟨(R u124 Z1454 124),(R (R Z4848 u8 8) u72 72),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2365 109),(R Z5778 u36 36),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6656,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4306 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5148 u36 36),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z7386,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z4618,Z1128,Z1128⟩,⟨Z1966,(R Z5413 u20 20),Z1966,Z1966⟩,⟨Z2773,Z6278,Z2773,Z2773⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z3978 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1354,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1354,Z1354⟩,⟨(R Z2239 u99 99),Z5619,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2934 113),Z6540,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4176,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5849 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6696,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z924,(R Z4343 u106 106),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5207 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6086,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R Z7698 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,Z4687,Z1186,Z1186⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5445,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2796,Z6376,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4000 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R (R Z4809 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u45 Z2303 45),Z5676,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2997 u106 106),(R Z6574 u99 99),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4226 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5974,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4433,Z967,Z967⟩,⟨(R Z1763 u106 106),Z5259,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2626 u99 99),(R Z6134 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3467,(R Z7776 u99 99),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,Z4511,Z1029,Z1029⟩,⟨(R Z1869 u99 99),(R (R Z5333 u20 20) u106 106),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u124 Z2674 124),(R Z6198 u99 99),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u109 Z2122 109),(R Z5514 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z6426,Z2843,Z2843⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4028 u8 8) u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1414,(R (R Z4833 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z5739,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z6620,Z3041,Z3041⟩⟩,⟨⟨Z776,(R (R Z4276 u20 20) u36 36),Z776,Z776⟩,⟨(R u29 Z1564 29),Z5093,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6016,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7344 u99 99),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4572 u36 36),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z5381 u20 20) u36 36),Z1936,Z1936⟩,⟨Z2748,Z6240,Z2748,Z2748⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨Z1323,(R (R (R Z4777 u8 8) u72 72) u106 106),Z1323,Z1323⟩,⟨Z2203,(R Z5570 u106 106),Z2203,Z2203⟩,⟨(R u128 Z2877 128),Z6510,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,⟨(R u29 Z1469 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),(R Z5796 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6664,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4312 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 Z1617 24),Z5163,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,Z7523,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R Z1143 u88 88),(R Z4652 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R Z5421 u36 36),Z1972,Z1972⟩,⟨Z2777,Z6286,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z3983 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1358,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1358,Z1358⟩,⟨Z2243,(R Z5632 u106 106),Z2243,Z2243⟩,⟨Z2952,Z6548,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z581 12),Z4188,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1493 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z5874,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6756,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z928,Z4368,Z928,Z928⟩,⟨(R Z1733 u36 36),(R Z5215 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2586 49),Z6094,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3390,Z7725,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,Z4702,Z1192,Z1192⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5460,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2816 103),Z6384,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4005 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R (R Z4814 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R Z5691 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3015,(R Z6582 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R Z695 u16 16),Z4235,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2494 49),Z5986,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3233 u64 64),Z7029,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z971,Z4446,Z971,Z971⟩,⟨(R Z1789 u36 36),(R (R Z5270 u36 36) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6146,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨Z3493,Z7801,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7821,(R u1 Z6 1)⟩,⟨Z983,Z4464,Z983,Z983⟩,⟨Z1858,(R Z5294 u106 106),Z1858,Z1858⟩,⟨(R u124 Z2662 124),Z6156,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z183,Z3794,Z183,Z183⟩,⟨(R Z1197 u88 88),Z4720,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2057 103),(R Z5469 u36 36),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2823 103),Z6394,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,(R (R Z4820 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R Z5716 u36 36),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),(R Z6592 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z713 80),Z4251,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1531 93),Z5072,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z5994 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7180,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1037 u88 88),Z4531,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1894 u39 39),(R Z5361 u20 20),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2693 49),Z6208,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4764 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z5530,Z2150,Z2150⟩,⟨Z2852,Z6436,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4034 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1441,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1441,Z1441⟩,⟨(R u45 Z2337 45),(R (R Z5754 u36 36) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z6636,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4292 u20 20),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1569 29),Z5123,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7362 u99 99),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1099 24),(R Z4595 u106 106),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1948,(R (R Z5397 u20 20) u106 106),Z1948,Z1948⟩,⟨Z2757,(R Z6258 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1342,(R (R Z4783 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2212,Z5597,Z2212,Z2212⟩,⟨Z2893,Z6520,Z2893,Z2893⟩⟩,⟨⟨(R Z562 u76 76),Z4143,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z5806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3094 124),Z6678,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4328,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1659,(R Z5193 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,Z7542,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R Z4666 u106 106),Z1148,Z1148⟩,⟨(R u103 Z2006 103),Z5434,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2782,Z6360,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3990 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,(R (R Z4801 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u124 Z2274 124),(R (R Z5665 u36 36) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2973 124),Z6558,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4203,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2470 80),Z5956,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3179 u64 64),Z6798,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z933,Z4408,Z933,Z933⟩,⟨Z1750,Z5233,Z1750,Z1750⟩,⟨(R u49 Z2591 49),Z6116,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,Z7744,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,Z7846,(R u1 Z11 1)⟩,⟨Z988,Z4471,Z988,Z988⟩,⟨Z1862,Z5309,Z1862,Z1862⟩,⟨Z2667,Z6178,Z2667,Z2667⟩⟩,⟨⟨(R Z191 u76 76),Z3811,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1203 24),(R (R Z4751 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2062 103),Z5480,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2830 103),Z6412,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z491,(R (R Z4015 u8 8) u72 72),Z491,Z491⟩,⟨Z1407,(R (R Z4825 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z5723,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3031 124),Z6604,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4257 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5078 u20 20) u36 36),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6002,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7241,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),Z4551,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5367 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6216,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z256,Z3861,Z256,Z256⟩,⟨(R u93 Z1299 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5540,Z2157,Z2157⟩,⟨(R Z2861 u64 64),Z6494,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z529,(R (R Z4043 u8 8) u72 72),Z529,Z529⟩,⟨(R u124 Z1448 124),(R (R Z4844 u8 8) u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2359 109),(R Z5774 u36 36),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3082 124),Z6646,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4298 u20 20),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),Z5142,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6040,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z7375,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1111 24),Z4604,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,(R Z5406 u20 20),Z1962,Z1962⟩,⟨Z2769,Z6272,Z2769,Z2769⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3894 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1349,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1349,Z1349⟩,⟨(R Z2236 u99 99),(R Z5611 u36 36),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2927 113),(R Z6534 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4156,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R Z5841 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3098 124),Z6690,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z921,Z4334,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5199 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6080,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,Z7559,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),Z4676,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2019 103),Z5441,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,(R Z6368 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3996 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1380,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1380,Z1380⟩,⟨(R u45 Z2297 45),(R Z5670 u36 36),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2985 124),(R Z6570 u99 99),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4216 u36 36),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u128 Z2478 128),Z5964,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3183,Z6927,Z3183,Z3183⟩⟩,⟨⟨(R Z959 u20 20),Z4426,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u106 106),Z5252,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),Z6128,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R Z7769 u99 99),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z4492,Z1023,Z1023⟩,⟨(R Z1866 u99 99),(R Z5318 u20 20),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u124 Z2671 124),Z6192,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4755 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u45 Z2084 45),Z5504,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6420,Z2835,Z2835⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4024 u8 8) u72 72) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1411,(R (R Z4829 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2329,(R Z5734 u106 106),Z2329,Z2329⟩,⟨(R u124 Z3035 124),Z6612,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4266 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1555 29),(R Z5087 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6010,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3300 128),Z7312,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R Z4556 u36 36),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1928,(R (R Z5377 u20 20) u36 36),Z1928,Z1928⟩,⟨Z2734,Z6224,Z2734,Z2734⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1316,(R (R Z4773 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2197,Z5553,Z2197,Z2197⟩,⟨(R u128 Z2871 128),Z6502,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,⟨(R u124 Z1457 124),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2381 u106 106),(R Z5784 u36 36),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u124 Z3086 124),Z6658,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4308 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5158 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z7390,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z4620,Z1139,Z1139⟩,⟨Z1967,(R Z5414 u20 20),Z1967,Z1967⟩,⟨Z2774,Z6280,Z2774,Z2774⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z3979 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1355,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),Z1355,Z1355⟩,⟨(R Z2240 u99 99),Z5621,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2939 113),Z6542,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4182,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1490 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),(R Z5852 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6704,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z925,Z4354,Z925,Z925⟩,⟨Z1712,Z5208,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6088,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3382,(R Z7703 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,Z4688,Z1187,Z1187⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5447 u106 106),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2802,Z6378,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4002 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R (R Z4811 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u45 Z2312 45),Z5678,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R Z6576 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4227 u106 106),Z671,Z671⟩,⟨(R u29 Z1507 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z5976,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3228,Z7010,Z3228,Z3228⟩⟩,⟨⟨Z968,Z4436,Z968,Z968⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5261 u106 106),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2628,(R Z6136 u99 99),Z2628,Z2628⟩,⟨Z3488,(R Z7785 u99 99),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R Z4516 u36 36),Z1030,Z1030⟩,⟨Z1870,(R (R Z5342 u20 20) u36 36),Z1870,Z1870⟩,⟨Z2677,(R Z6200 u99 99),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R Z4759 u8 8) u72 72),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u109 Z2128 109),Z5517,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2844 24),Z6428,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z512,(R (R Z4030 u8 8) u72 72),Z512,Z512⟩,⟨(R u12 Z1416 12),(R (R Z4834 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2333 45),Z5741,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3042,Z6624,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z806 80),(R Z4277 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),Z5101,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6018,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3305 128),Z7345,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z4573 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R (R Z5383 u20 20) u106 106),Z1937,Z1937⟩,⟨Z2749,Z6242,Z2749,Z2749⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1327,(R (R Z4778 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2206,Z5573,Z2206,Z2206⟩,⟨Z2878,Z6512,Z2878,Z2878⟩⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,⟨(R u29 Z1471 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z5798 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6666,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5164,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6064,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,(R Z7531 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R Z4654 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1973,Z5422,Z1973,Z1973⟩,⟨Z2778,Z6288,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3984 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1359,Z1359⟩,⟨(R u12 Z2246 12),Z5649,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2963,Z6550,Z2963,Z2963⟩⟩,⟨⟨(R u12 Z585 12),(R Z4190 u20 20),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1494 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5914,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6757,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z929,Z4380,Z929,Z929⟩,⟨(R Z1734 u36 36),Z5218,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2587 49),Z6096,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3410,(R Z7733 u99 99),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3769,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1193,Z4703,Z1193,Z1193⟩,⟨Z2030,Z5463,Z2030,Z2030⟩,⟨Z2817,Z6386,Z2817,Z2817⟩⟩,⟨⟨Z455,(R (R Z4006 u8 8) u72 72),Z455,Z455⟩,⟨Z1395,(R (R Z4815 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z5701,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,(R Z6584 u99 99),Z3016,Z3016⟩⟩,⟨⟨Z696,Z4237,Z696,Z696⟩,⟨(R u93 Z1527 93),(R Z5057 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z5988,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3234 u64 64),Z7057,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z972,Z4450,Z972,Z972⟩,⟨(R Z1791 u39 39),(R Z5278 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6148,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7825,(R u1 Z7 1)⟩,⟨Z984,Z4466,Z984,Z984⟩,⟨Z1859,(R Z5296 u106 106),Z1859,Z1859⟩,⟨(R u124 Z2663 124),Z6158,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3795,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1198 u88 88),Z4730,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2058 103),(R Z5474 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2827 103),Z6396,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1403,(R (R Z4821 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u109 Z2321 109),(R Z5718 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3026 124),(R Z6594 u99 99),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z715,Z4252,Z715,Z715⟩,⟨(R u93 Z1532 93),(R Z5073 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z5996 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7181,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1038 u88 88),Z4546,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5362 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6210,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3852,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R Z4766 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5533,Z2151,Z2151⟩,⟨(R u24 Z2853 24),Z6438,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4035 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1443 124),(R (R Z4840 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2338 45),(R (R Z5770 u36 36) u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6638,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4293 u20 20),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5128 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3310 128),(R Z7364 u99 99),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1106 24),(R Z4596 u106 106),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1953,(R (R Z5399 u20 20) u106 106),Z1953,Z1953⟩,⟨Z2763,(R Z6260 u99 99),Z2763,Z2763⟩⟩,⟨⟨(R Z296 u72 72),Z3883,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1344,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1344,Z1344⟩,⟨Z2214,(R Z5598 u36 36),Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z6524,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u76 76),Z4146,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),(R (R (R (R Z4861 u8 8) u36 36) u72 72) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5812,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6680,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4330 u36 36),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5194 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6074,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,Z7543,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1149 24),(R Z4667 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2011 103),(R Z5436 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2783,Z6362,Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3991 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1369,(R (R Z4802 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u124 Z2276 124),(R Z5666 u36 36),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2976 124),Z6560,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4206,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R (R (R Z4888 u8 8) u72 72) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5958,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R Z3180 u64 64),Z6831,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z934,Z4418,Z934,Z934⟩,⟨Z1751,Z5234,Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z6118,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z7746,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1017,(R Z4476 u36 36),Z1017,Z1017⟩,⟨Z1863,Z5312,Z1863,Z1863⟩,⟨(R u124 Z2668 124),Z6180,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3813,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1205 24),(R (R (R Z4752 u8 8) u20 20) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2068,(R Z5493 u106 106),Z2068,Z2068⟩,⟨Z2831,(R Z6414 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z502,(R (R Z4016 u8 8) u72 72),Z502,Z502⟩,⟨Z1408,(R (R Z4826 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z5724,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3032 124),Z6606,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4258 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5079 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6004,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7245,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1042,Z4552,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5373 u20 20) u36 36),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6218,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1304,(R (R Z4770 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2158,(R (R Z5544 u36 36) u106 106),Z2158,Z2158⟩,⟨Z2867,Z6496,Z2867,Z2867⟩⟩,⟨⟨Z531,(R (R Z4044 u8 8) u72 72),Z531,Z531⟩,⟨Z1450,(R (R Z4845 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u109 Z2363 109),(R Z5775 u36 36),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6648,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4300 u20 20),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),Z5144,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z4608,Z1114,Z1114⟩,⟨Z1963,(R Z5407 u20 20),Z1963,Z1963⟩,⟨Z2770,Z6274,Z2770,Z2770⟩⟩,⟨⟨Z300,Z3922,Z300,Z300⟩,⟨Z1350,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1350,Z1350⟩,⟨(R Z2237 u99 99),(R Z5613 u36 36),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2928 113),(R Z6536 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4162 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R Z5842 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3102 124),Z6692,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z922,Z4336,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,Z6082,Z2574,Z2574⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),Z4680,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2023 103),Z5442,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2787,Z6370,Z2787,Z2787⟩⟩,⟨⟨Z429,(R (R Z3998 u8 8) u72 72),Z429,Z429⟩,⟨Z1381,(R (R Z4807 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u45 Z2298 45),(R Z5671 u36 36),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2987 124),(R Z6572 u99 99),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4218,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2479 80),Z5966,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3195 128),Z6951,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4427,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,Z5254,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z6130,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R Z7771 u99 99),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1024,Z4506,Z1024,Z1024⟩,⟨(R Z1867 u99 99),(R Z5325 u20 20),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u124 Z2672 124),Z6194,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R (R Z4756 u8 8) u72 72),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2107,Z5508,Z2107,Z2107⟩,⟨Z2840,Z6422,Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4025 u8 8) u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1412,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z5736 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,Z6614,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z758 80),(R Z4270 u20 20),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1556 29),Z5089,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6012,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7315,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4564 u36 36) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R (R Z5378 u20 20) u36 36),Z1931,Z1931⟩,⟨Z2736,Z6228,Z2736,Z2736⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1321,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1321,Z1321⟩,⟨Z2198,Z5557,Z2198,Z2198⟩,⟨Z2872,Z6504,Z2872,Z2872⟩⟩,⟨⟨Z555,(R Z4128 u20 20),Z555,Z555⟩,⟨(R Z1460 u76 76),(R (R Z4850 u8 8) u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2382,(R Z5785 u36 36),Z2382,Z2382⟩,⟨(R u124 Z3087 124),Z6660,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4309 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1595 93),Z5159,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6058,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,Z7493,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R Z4650 u106 106),Z1140,Z1140⟩,⟨Z1969,(R Z5417 u20 20),Z1969,Z1969⟩,⟨Z2775,Z6282,Z2775,Z2775⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z3980 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1356,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1356,Z1356⟩,⟨(R Z2241 u99 99),Z5623,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2942,Z6544,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z579 12),Z4184,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1491 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z5858,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,Z4356,Z926,Z926⟩,⟨Z1729,Z5210,Z1729,Z1729⟩,⟨(R u49 Z2578 49),Z6090,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,Z7707,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,Z4692,Z1190,Z1190⟩,⟨(R u103 Z2027 103),Z5453,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2805,Z6380,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4003 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z4812 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z5679,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,(R Z6578 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R Z693 u16 16),(R Z4228 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4899 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z5978,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3229,Z7012,Z3229,Z3229⟩⟩,⟨⟨Z969,(R Z4442 u106 106),Z969,Z969⟩,⟨(R (R Z1787 u36 36) u39 39),Z5264,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6138,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3489,(R Z7789 u99 99),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z4526 u106 106),Z1031,Z1031⟩,⟨Z1871,(R Z5343 u20 20),Z1871,Z1871⟩,⟨Z2681,Z6202,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u106 106),Z5520,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2846,Z6430,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4031 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1419 12),(R (R Z4836 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2334 45),Z5742,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,Z6630,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z807 80),(R Z4280 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1566 29),Z5104,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6020,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3306 128),Z7346,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R Z4576 u36 36),Z1091,Z1091⟩,⟨Z1940,(R Z5386 u20 20),Z1940,Z1940⟩,⟨Z2750,Z6244,Z2750,Z2750⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1330,(R (R Z4779 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2209,Z5586,Z2209,Z2209⟩,⟨(R u128 Z2880 128),Z6514,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4139,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2394 45),(R Z5800 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6668,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5172 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2551 113),(R Z6066 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,Z7539,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R Z4656 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,Z5425,Z1974,Z1974⟩,⟨Z2779,Z6350,Z2779,Z2779⟩⟩,⟨⟨Z343,(R (R (R Z3986 u8 8) u20 20) u72 72),Z343,Z343⟩,⟨Z1360,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1360,Z1360⟩,⟨(R u12 Z2249 12),(R Z5653 u36 36),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2965,Z6552,Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4196,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5930,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3158,Z6768,Z3158,Z3158⟩⟩,⟨⟨Z930,(R Z4381 u36 36),Z930,Z930⟩,⟨(R Z1735 u36 36),Z5220,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2588 49),Z6106,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,Z7741,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨Z1194,Z4707,Z1194,Z1194⟩,⟨Z2044,(R Z5464 u36 36),Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z6388,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z459,(R (R Z4007 u8 8) u72 72),Z459,Z459⟩,⟨Z1396,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z5703,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3017,(R Z6586 u99 99),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z708 80),Z4246,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),Z5062,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),Z5990,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3235 u64 64),Z7087,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z979,Z4451,Z979,Z979⟩,⟨Z1855,Z5279,Z1855,Z1855⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6150,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,⟨Z3496,Z7808,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39458 ok39458)
