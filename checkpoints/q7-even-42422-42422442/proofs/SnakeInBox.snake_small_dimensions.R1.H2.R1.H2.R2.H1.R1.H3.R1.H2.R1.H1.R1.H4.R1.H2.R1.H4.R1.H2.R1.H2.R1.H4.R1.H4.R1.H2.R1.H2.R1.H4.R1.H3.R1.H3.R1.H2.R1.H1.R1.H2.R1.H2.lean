import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 639588116121894924) (lf 57349)) (node (lf 99517413499013) (lf 1080981565829988419) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074909) (lf 9298167911833444024360) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 85221681004558) (lf 876647) (lf 876647))) (node (node (lf 110512261111943) (lf 3506487) (lf 828740400520232974) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 1008901980485435408) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101460473106039095304) (lf 8265060175009817395246) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1080992019110461640) (lf 1044925283906158628) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175837705) (lf 3219847) (lf 9076843001849941131286) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 7379481341585722294300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1080963974583681078) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1130522267014070342) (lf 7584194665) (lf 7584194665))) (node (node (lf 1261038683465875464) (lf 1008898686447255592) (lf 1107994367903711280) (lf 1261038683465875464)) (node (lf 93696104730989123407757334) (lf 8264961087021922041886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 1130485978969063432) (lf 1007709) (lf 1007709)) (node (lf 958569) (lf 639585919246123016) (lf 958569) (lf 958569)))) (node (node (node (lf 729663413244969092) (lf 3424537) (lf 8560027917512914272268) (lf 729663413244969092)) (node (lf 100617059377319) (lf 138549404876924) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 7379517379178834346028) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3342663) (lf 9076473705580984451092) (lf 13624500363)) (node (lf 1417261) (lf 963875879145439248) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 819754096684089396) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1130522264866586662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 95668450738192) (lf 1098968476816900132) (lf 14161436819)) (node (lf 62126769446929) (lf 819740902544556060) (lf 62126769446929) (lf 62126769446929)) (node (lf 2007261) (lf 963875881829974080) (lf 2007261) (lf 2007261)) (node (lf 16175169768) (lf 138004547862608) (lf 16175169768) (lf 16175169768))) (node (node (lf 10478164980977407000588) (lf 94568939765804) (lf 1062958370958999622) (lf 10478164980977407000588)) (node (lf 9076653869361651826838) (lf 8265060166213724373022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1130522262853320712) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 6125057697579801018376) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1220741) (lf 3227941) (lf 8707754992490189996044) (lf 1220741)) (node (lf 22542605918217) (lf 810734797835190288) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963845) (lf 8265060173910305767468) (lf 13758963845) (lf 13758963845)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3391835) (lf 1062930883168305172) (lf 95118293049477)) (node (lf 130303739076749) (lf 1008923970718318608) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 8265105214304626065460) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590573) (lf 10402529328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691175955) (lf 810737553593761820) (lf 1098968476817162276) (lf 3691175955)) (node (lf 1482805) (lf 8265105201110486532124) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 9298167929425630068808) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 1071984265065775208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14966579351) (lf 1135006073083625524) (lf 1099005860212703312) (lf 14966579351)) (node (lf 466985) (lf 8264916056523206393896) (lf 466985) (lf 466985)) (node (lf 16980386013) (lf 698140415009931276) (lf 16980386013) (lf 16980386013)) (node (lf 8523849793) (lf 972852292208689160) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 6789077437138304417806) (lf 13355786375)) (node (lf 57727649128457) (lf 1080956277062172688) (lf 57727649128457) (lf 57727649128457)) (node (lf 118210990497927) (lf 7379517380278345973806) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1062934734277804054) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879765196806) (lf 3342697) (lf 9076545764274534137878) (lf 9961448981879765196806)) (node (lf 91276186993368266130636814) (lf 6346436651858344083484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 8265042165009354391606) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194343) (lf 101165472284728) (lf 16175194343) (lf 16175194343))) (node (node (lf 819742003734659206) (lf 864780749256523806) (lf 9076626837863919976486) (lf 819742003734659206)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9298167937122211463254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 5239505895649074839560) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 352291) (lf 1080969471201927232) (lf 352291) (lf 352291)) (node (lf 94905178124558540946620442) (lf 7896071247040891846696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 1044920335097200652) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 972852292208951304) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3211535) (lf 666609713886167052) (lf 90119)) (node (lf 8412490009117514285188) (lf 1080987063388209187) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389107741) (lf 1134999473530830888) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3473723) (lf 1107963581577953294) (lf 900812293645844612)) (node (lf 1400875) (lf 918833285130780688) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9298122879135705120814) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 1071946881670430756) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10035244958226898321416) (lf 3506557) (lf 6789149506826970382372) (lf 10035244958226898321416)) (node (lf 62125695688749) (lf 7379508363183486566428) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 7584194609) (lf 1130533262130511942) (lf 7584194609) (lf 7584194609))) (node (node (lf 1261056277933621256) (lf 783720904101576748) (lf 134148203872304) (lf 1261056277933621256)) (node (lf 105015777091735) (lf 7379562407478526738462) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007711) (lf 1130494775062216712) (lf 1007711) (lf 1007711)) (node (lf 7852597305) (lf 7305577260705321746440) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 891789696731316236) (lf 2483101701)) (node (lf 127005875314855) (lf 774704900767711248) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 819749698637578284) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 137998641790996) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740152582155) (lf 3375437) (lf 738671708118220820) (lf 24740152582155)) (node (lf 59926672416805) (lf 105561572507664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1130533259983028262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3556941843) (lf 117653516083216) (lf 7969822192339821985828) (lf 3556941843)) (node (lf 91882494649641645356941328) (lf 9298023790048298139676) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1761367) (lf 9298239982621621616704) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 138005084799056) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312397) (lf 864786796906020910) (lf 8707836089169320017990) (lf 10537312397)) (node (lf 3825655861) (lf 8855401012569777553438) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395)) (node (lf 8389566557) (lf 8560027915313891016712) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1098955282677628940) (lf 1543577607)) (node (lf 57727649128487) (lf 963857187447488528) (lf 57727649128487) (lf 57727649128487)) (node (lf 125358017413252) (lf 8265105209906579554348) (lf 125358017413252) (lf 125358017413252)) (node (lf 7047274535) (lf 747682760361295894) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907278172292) (lf 3318163) (lf 738672805482364950) (lf 774704907278172292)) (node (lf 1062944631225090188) (lf 1080987063388209168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040681671) (lf 9298167918430513791028) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167084) (lf 127553751547952) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3691175943) (lf 918823944650850332) (lf 8707908128071660404772) (lf 3691175943)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1135017065716875336) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 1130538761970434152) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953313437) (lf 1008906378532118582) (lf 1108015258624950352) (lf 12953313437)) (node (lf 106115288703145) (lf 7379481348182792060968) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810589) (lf 1130494775330652172) (lf 1810589) (lf 1810589)) (node (lf 8523751521) (lf 1107960283043069960) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 6125057700878335901710) (lf 11208417415)) (node (lf 89464347826477860678565896) (lf 810742494416699408) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575462789254) (lf 8855256906177794457646) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266164902) (lf 1107970730551590934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3244399) (lf 1107967979624464406) (lf 11745222795)) (node (lf 96218744414351) (lf 756690507761254428) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 7896125297933001785398) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 1044936279022436408) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 963857187447791646) (lf 1071947978161913894) (lf 963870386419851398)) (node (lf 1098977826827436180) (lf 7895990176750040891422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 1135024762298269782) (lf 5973401673) (lf 5973401673)) (node (lf 135805122822326) (lf 7305541231908302716936) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1466531) (lf 105561572532288) (lf 1466531) (lf 1466531)) (node (lf 2056383) (lf 7896107275837910876200) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 1071941932861472780) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 1098953083654373384) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 8559955859918876213260) (lf 1204357)) (node (lf 30239724216359) (lf 1135030262339436640) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1044920335231418382) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3375425) (lf 972855590743834638) (lf 1138699)) (node (lf 3154468875) (lf 98964502642704) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 1008901982499110958) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 137999849750566) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605734408) (lf 3441023) (lf 8560036937906308562980) (lf 10035389090457605734408)) (node (lf 62125695688721) (lf 8855247889082935050268) (lf 62125695688721) (lf 62125695688721)) (node (lf 2007251) (lf 7896125303430559924288) (lf 2007251) (lf 2007251)) (node (lf 62129454063665) (lf 1130537660177088582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 221203) (lf 864785697394393132) (lf 1108015258624950320) (lf 221203)) (node (lf 135802102669463) (lf 864777998329970718) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1130504670667014152) (lf 1827037) (lf 1827037)) (node (lf 729145) (lf 6124994647185017716744) (lf 729145) (lf 729145)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 1071933684510490636) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 918820090991050768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806208975238779568176) (lf 864785694911365164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 1130512368053829652) (lf 1908965) (lf 1908965))) (node (node (lf 24740957921293) (lf 3178833) (lf 972858889278455828) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 1080973869248479248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249052440094493458444) (lf 7896107282434980642868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130307900154029) (lf 1107976778201088038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10537312403) (lf 138549404860432) (lf 7969885242734605287460) (lf 10537312403)) (node (lf 7717953587) (lf 8855337961075482624028) (lf 7717953587) (lf 7717953587)) (node (lf 52232641372183) (lf 8265060189303468556360) (lf 52232641372183) (lf 52232641372183)) (node (lf 16309182643) (lf 1062968269717995608) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 95668451393582) (lf 9076843028238220197958) (lf 1302559)) (node (lf 3825655849) (lf 9298167906335885885470) (lf 3825655849) (lf 3825655849)) (node (lf 6510321741) (lf 1130537656016338952) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128732) (lf 7305658325498614562824) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 9076842996352382992396) (lf 2617368583)) (node (lf 31339370061861) (lf 86869874556944) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027664485213765386246) (lf 9298167914032467279916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 137998776008726) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7969732112650693017622) (lf 7527046286980775231620)) (node (lf 26941189349391) (lf 131949851967504) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966907023) (lf 1135006070600597556) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 130852286480432) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447049751) (lf 1134996726765027356) (lf 828753594659766310) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 6346436652957855711262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 963882478899740748) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 1130537662727225452) (lf 8523800663) (lf 8523800663))) (node (node (lf 12886196380) (lf 900825483422752832) (lf 9076861052532334362712) (lf 12886196380)) (node (lf 105565532881064) (lf 7084360464600666636328) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826911) (lf 137998104920076) (lf 1826911) (lf 1826911)) (node (lf 1024097) (lf 9002839845076273135624) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1122313) (lf 3375413) (lf 738668409583337486) (lf 1122313)) (node (lf 101716168335497) (lf 918828887084204048) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 7896071250339426730030) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 90170355744804) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745353871) (lf 3482023) (lf 8560181045397803286550) (lf 11745353871)) (node (lf 131404458746023) (lf 7084324429206577840156) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750363153) (lf 8265105215404137693238) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 1071957876786708536) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972877333) (lf 1134996726899245086) (lf 9076861025044543668262) (lf 5972877333)) (node (lf 65424767508519) (lf 7379508364282998194206) (lf 65424767508519) (lf 65424767508519)) (node (lf 729161) (lf 1135039055949430896) (lf 729161) (lf 729161)) (node (lf 7986913369) (lf 8707493781512778776584) (lf 7986913369) (lf 7986913369))) (node (node (lf 55528894341157) (lf 109959619084355) (lf 55528894341157) (lf 55528894341157)) (node (lf 1400987) (lf 900812292907139112) (lf 1400987) (lf 1400987)) (node (lf 6510321745) (lf 1107970729880502284) (lf 6510321745) (lf 6510321745)) (node (lf 3514795) (lf 9076770936559321677832) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 738667307924226060) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 123153758814275) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 7896017206044386557996) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3547567) (lf 9076842997451894620174) (lf 11476770955)) (node (lf 15772000427) (lf 1008906378532012048) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 7896026217641687826484) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 86865915133968) (lf 90165322580004) (lf 12013707411)) (node (lf 62126769446957) (lf 7896026204447548293148) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832836757) (lf 918839885556187200) (lf 14832836757) (lf 14832836757)) (node (lf 132507124990184) (lf 138003205521488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 1107986671322398776) (lf 1269907)) (node (lf 7010591510958326464662) (lf 8855337962174994251806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 85221278613512) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 675614716265152520) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 7969822179145682452492) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1134992876326060048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 8855337969871575646252) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130531059751780372) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8707754996888236507156) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 1008918473160097808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 900818889976905780) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091597) (lf 101163324604464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147990677) (lf 711654507528044572) (lf 972867685371740196) (lf 12147990677)) (node (lf 12282388627) (lf 8265060165114212745244) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 8265105225299742343240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 1108004265991782488) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777399822) (lf 918833290969448500) (lf 1044953867785797712) (lf 10551960982613777399822)) (node (lf 3825639465) (lf 1134993975972691998) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 698136016963354636) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 8781397851398063046664) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 6789068429939049660430) (lf 4765048839)) (node (lf 57728185999397) (lf 900812289282998288) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 1135001672554086444) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 85222218137622) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3178857) (lf 747680004737122326) (lf 25840603766799)) (node (lf 61026184060943) (lf 6715326497336932417564) (lf 61026184060943) (lf 61026184060943)) (node (lf 122059348295822) (lf 8855301946572114755638) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503584177088541573166) (lf 135250333057072) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 1098969576328527910) (lf 100615985488007)) (node (lf 134702322573461) (lf 8855193846986918133790) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 9298239989218691383372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 1108016360619688046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15033958558) (lf 963875879145463872) (lf 9076897090125446414440) (lf 15033958558)) (node (lf 516147) (lf 8855256902879259574312) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1130512367516958732) (lf 8523604055) (lf 8523604055)) (node (lf 925793) (lf 8560181037701221892104) (lf 925793) (lf 925793)))) (node (node (node (lf 2751602697) (lf 3506485) (lf 8781388847497343172622) (lf 2751602697)) (node (lf 128105521160357) (lf 1135001672419213328) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 8265042160611307880494) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608430249) (lf 1130512369127571492) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3277175) (lf 1062931982679932950) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 8855211860285916020764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716465226405969936) (lf 8855446061760190873654) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913457) (lf 1130538758749208632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825377289) (lf 774711505823563816) (lf 1098979471933243440) (lf 3825377289)) (node (lf 93694038668630720082395158) (lf 810734802801426462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687688) (lf 1130480481410842632) (lf 123159866687688) (lf 123159866687688)) (node (lf 974905) (lf 6051171642093026263048) (lf 974905) (lf 974905))) (node (node (lf 88255274414894044026257412) (lf 1080976071694614604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 8855401018067335692328) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 738675560569667598) (lf 15101305049) (lf 15101305049)) (node (lf 3227913) (lf 8781713103371979554824) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 639588118269378572) (lf 90117)) (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107765) (lf 1008898683964227624) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 78073580355598) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 3359035) (lf 78070694674446) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 1135002771930857488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532535098123534344) (lf 8855355985369596788782) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1080992019110461608) (lf 1130531060825522212) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361882121) (lf 3375485) (lf 9076861016248450646038) (lf 44531361882121)) (node (lf 26941189365801) (lf 7895990175650529263644) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761491) (lf 1135007170112225334) (lf 1761491) (lf 1761491)) (node (lf 62129722695761) (lf 1044943975603830854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056275651919880) (lf 1008898681950724136) (lf 118753162035248) (lf 1261056275651919880)) (node (lf 101717107957927) (lf 8855256897381701435422) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 738675560167014408) (lf 761883) (lf 761883)) (node (lf 958553) (lf 7969633025762309292040) (lf 958553) (lf 958553)))) (node (node (node (lf 1089541) (lf 3490073) (lf 9076536751577721241612) (lf 1089541)) (node (lf 96218610196615) (lf 138546921832515) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 7527091331768779194412) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 747682760227078164) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 6125057704176870785044) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 1008911876090232848) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 7379562419573154644020) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1044926383417786406) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 98966985670672) (lf 1107975676205858852) (lf 7748434236364146507923)) (node (lf 91882494649641645491191848) (lf 7379562406379015110684) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1810581) (lf 8855446067257749012544) (lf 1810581) (lf 1810581)) (node (lf 1990771) (lf 130852286480464) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 94566456254508) (lf 1098987168514834502) (lf 10478164998020038606868)) (node (lf 9076653868811560468630) (lf 8855355976573503766558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 738665108900970504) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1351813) (lf 3260709) (lf 9076689873965052117004) (lf 1351813)) (node (lf 57727112241189) (lf 819741997224149008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646725) (lf 8855355984270085161004) (lf 1646725) (lf 1646725)) (node (lf 7449944167) (lf 1130537656821645332) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3440987) (lf 8707908119275567382548) (lf 112710479093893)) (node (lf 95119165653132) (lf 1080981565829988368) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832738445) (lf 8855401024664405458996) (lf 14832738445) (lf 14832738445)) (node (lf 130307497500845) (lf 16844980272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563207) (lf 864780749122306076) (lf 1107975676206120996) (lf 2080563207)) (node (lf 29140480991253) (lf 9298122869240100470812) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 1008916276150272072) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662517) (lf 1130534363923857512) (lf 16443662517) (lf 16443662517))) (node (node (lf 12819095695) (lf 98966986276916) (lf 1108013059601662032) (lf 12819095695)) (node (lf 106115288719541) (lf 8855211866882985787432) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 738675560435449868) (lf 15101304989) (lf 15101304989)) (node (lf 1040497) (lf 1044909887320358920) (lf 1040497) (lf 1040497)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 675618014800035854) (lf 10134610055)) (node (lf 57728185999369) (lf 1134999473395925008) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 7527091332868290822190) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1071941933532561430) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 3244397) (lf 828744798566744086) (lf 9961448981879698046982)) (node (lf 91277957943850287122169894) (lf 7379454319987958022172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 8855337975369133785142) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 138001057972280) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963857191810515078) (lf 864777994370547742) (lf 9076689888258703278118) (lf 963857191810515078)) (node (lf 828761849185206420) (lf 7895981169550786134046) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 1008923972731666518) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 6051162634893771505672) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1130531059214909452) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 1044909887320621064) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 6789068428839538032652) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1080987066810892384) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 85221681266702) (lf 1892581) (lf 1892581))) (node (node (lf 900812293645844612) (lf 3506491) (lf 828740402130911246) (lf 900812293645844612)) (node (lf 3154485291) (lf 963869282075574288) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 963865986225324078) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 7305658340891777351716) (lf 10035389073414974177288)) (node (lf 26941189333009) (lf 7527082315773431414812) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430134419) (lf 8855337980866691924032) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 1071965573368102982) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 810742501865848876) (lf 1044953867785797680) (lf 1269787)) (node (lf 135802505339063) (lf 7896071241543333707806) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 85221278351368) (lf 680011) (lf 680011)) (node (lf 7852466233) (lf 666607517010395144) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 76971183046668) (lf 1409392645)) (node (lf 100617059360903) (lf 810733698323546128) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 7379562415175108132908) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 828747553519894548) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 3391821) (lf 8560027921910960783380) (lf 24740957888523)) (node (lf 59926672416781) (lf 918844280247222288) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162635) (lf 9298023803242437673012) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057873069) (lf 1071947981182058534) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004465171) (lf 123156241842192) (lf 8560118002699601379364) (lf 29139004465171)) (node (lf 1466419) (lf 864776898818342940) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 1080969472141819968) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 138005219033168) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832345229) (lf 1008901980485607470) (lf 9076770970644182138950) (lf 14832345229)) (node (lf 3825655861) (lf 9298122870339612098590) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 1071941932593037320) (lf 1663131) (lf 1663131)) (node (lf 8389501021) (lf 8707601867903835865096) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1107962482066587660) (lf 2617319431)) (node (lf 31338833174537) (lf 1008893184392282128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130494776001740822) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095354028164) (lf 3375457) (lf 6789140491931134230550) (lf 918820095354028164)) (node (lf 129753983254668) (lf 1135030259721961488) (lf 129753983254668) (lf 129753983254668)) (node (lf 13624729743) (lf 1008905281033994292) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 138004279394352) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838921751) (lf 963856087936163868) (lf 9076843009546522525732) (lf 5838921751)) (node (lf 93089501971846011145191444) (lf 1008892086894460956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 8265105227498765598796) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 1071986464089030764) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100797085) (lf 1135007172595253302) (lf 1108019656671526992) (lf 15100797085)) (node (lf 105565532897460) (lf 8264925063722461151272) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353229) (lf 76969035390988) (lf 16980353229) (lf 16980353229)) (node (lf 8523751489) (lf 7305739390291907379208) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 738668407435853838) (lf 13355901063)) (node (lf 101716168335525) (lf 819749693805658128) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9297978763947629002798) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1130538756467507222) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3285391) (lf 828744800177422358) (lf 96217938911367)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 8265060179407863906358) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796782) (lf 1130531062167699512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 1008893184392585246) (lf 8560262118987189125158) (lf 7896026205551422750854)) (node (lf 1098979476296204436) (lf 8264925058224903012382) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 729175) (lf 9298240000213807661152) (lf 729175) (lf 729175)) (node (lf 1112522164304265398) (lf 630578719991365640) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 918844280247222339) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 8265042157312772997160) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 1107960283043332104) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 675616913140924428) (lf 1335429)) (node (lf 30239724199943) (lf 1135030259721961539) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 783720901618548780) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1130531059349127182) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3408193) (lf 1044913185855504398) (lf 1006739467)) (node (lf 7181033515) (lf 900819985864507408) (lf 7181033515) (lf 7181033515)) (node (lf 15638143177) (lf 9298239972726016966702) (lf 15638143177) (lf 15638143177)) (node (lf 16040943819) (lf 828753601303609382) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3506559) (lf 8707610890496253411364) (lf 1543675923)) (node (lf 26941055115281) (lf 7084369465202851627036) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728661) (lf 8265060184905422045248) (lf 1728661) (lf 1728661)) (node (lf 7583965233) (lf 1107994370387132486) (lf 7583965233) (lf 7583965233))) (node (node (lf 221195) (lf 900814494413422636) (lf 8707755016679445807160) (lf 221195)) (node (lf 100617327796375) (lf 7527172388865490616350) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 891797947497889800) (lf 1810643) (lf 1810643)) (node (lf 7047159865) (lf 675614714117668872) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 1098955282677366796) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 963856087935844368) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575609) (lf 7527172396562072010796) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 85222083919892) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3244369) (lf 828743700665794580) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 1135017065582231568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386380) (lf 8265042163909842763828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104396091621) (lf 1130538757541249062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147925139) (lf 8456003600) (lf 8560181053094384680996) (lf 12147925139)) (node (lf 12282405043) (lf 9298059818845317169180) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1130533263338471512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551816850382935736334) (lf 95665967882286) (lf 9076861042636729712710) (lf 10551816850382935736334)) (node (lf 3825655849) (lf 1008893186406088734) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1107970729612066824) (lf 8389402717) (lf 8389402717)) (node (lf 139105000063196) (lf 747672310303211528) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 9076861010750892507148) (lf 4764852231)) (node (lf 26940786647049) (lf 774711497837576208) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736542807803314182) (lf 1008900882987483180) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1130504671606538262) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707908) (lf 3514795) (lf 8560027923010472411158) (lf 918828892453707908)) (node (lf 61026184060971) (lf 138546921832464) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040648847) (lf 7379562420672666271798) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 138004682096688) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985488019) (lf 89620667678748) (lf 91264834207782) (lf 100615985488019)) (node (lf 93091568025198314593222676) (lf 7527028273677414498334) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 8855446073854818779212) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 1108015261108060268) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033680028) (lf 918839888039215168) (lf 8781713156148537688168) (lf 15033680028)) (node (lf 516157) (lf 8264952085320225423400) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 828747552983023628) (lf 6510338135) (lf 6510338135)) (node (lf 1024065) (lf 9076626821371245559816) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1140924423) (lf 3391797) (lf 7969732108252646506510) (lf 1140924423)) (node (lf 128105521160359) (lf 963864884028997648) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 137999715532836) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783713206178758790) (lf 3539313) (lf 9076689879462610255894) (lf 783713206178758790)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843385361) (lf 8855401025763917086774) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946225) (lf 1130534360702631992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825393673) (lf 1134993975838007326) (lf 101160438923312) (lf 3825393673)) (node (lf 65424767508503) (lf 7896017198347805163550) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 129752774959212) (lf 15101272279) (lf 15101272279)) (node (lf 7986913337) (lf 9002641686692668473352) (lf 7986913337) (lf 7986913337))) (node (node (lf 88253503491431971867082756) (lf 963882476215304259) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2056363) (lf 8265060171711282511912) (lf 2056363) (lf 2056363)) (node (lf 6510288977) (lf 1130538755796418572) (lf 6510288977) (lf 6510288977)) (node (lf 3383707) (lf 8707908112678497615880) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3358995) (lf 7305649320498383061004) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135039058432458864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1098963530759962638) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3162439) (lf 9076861011850404134926) (lf 13624254603)) (node (lf 11745452171) (lf 100064014286864) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 8264961099116549947444) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 59930564993069) (lf 91269867634726) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161191059) (lf 92369915805712) (lf 972867685371478052) (lf 14161191059)) (node (lf 62125695672337) (lf 8264961085922410414108) (lf 62125695672337) (lf 62125695672337)) (node (lf 2007257) (lf 8265105220901695832128) (lf 2007257) (lf 2007257)) (node (lf 132507124990184) (lf 127553751547984) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269899) (lf 1080958479508570156) (lf 9076861034940148318264) (lf 1269899)) (node (lf 9076653869361651925158) (lf 9298059819944828796958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 74775045734408) (lf 1827027) (lf 1827027)) (node (lf 1007731) (lf 8559964864919107715080) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 9002839847275296391180) (lf 11074117765)) (node (lf 1384489) (lf 85770362912784) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 9298059827641410191404) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 1062934734143586324) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049483) (lf 3473751) (lf 9076689878363098628116) (lf 95118293049483)) (node (lf 95119232770189) (lf 1080976068271767568) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480331) (lf 8265060178308352278580) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 138001057775664) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 810733704834072708) (lf 756694358065217564) (lf 1044925280483409956) (lf 810733704834072708)) (node (lf 16308953267) (lf 8855355975473992138780) (lf 16308953267) (lf 16308953267)) (node (lf 103367511405016791359471638) (lf 8855401035659521736776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564533) (lf 1130538760896692312) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 1062968266563715152) (lf 86441664369572064459407374)) (node (lf 3825639465) (lf 6420241649148895789096) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 639588121155059724) (lf 8389369885) (lf 8389369885)) (node (lf 1040509) (lf 828737101985349640) (lf 1040509) (lf 1040509)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 666610815545278478) (lf 9597689991)) (node (lf 57727112224777) (lf 918826688060915728) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 8264952088618760306734) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1130522263792844822) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 3211625) (lf 6789149499130388987926) (lf 25840603750411)) (node (lf 25841409253391) (lf 7379409283991684235292) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855441318030) (lf 9298023804341949300790) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503584177088541540398) (lf 138005219033136) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118208171532423) (lf 783715955963707422) (lf 1107976775717486630) (lf 118208171532423)) (node (lf 101716973625493) (lf 756691607272882206) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1080976069211586636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113039213249465437307715638) (lf 1130538762373087342) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 15033958556) (lf 1008911880586788928) (lf 9076870070726705397868) (lf 15033958556)) (node (lf 516139) (lf 9297978760649094119464) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 85221547048972) (lf 6376054815) (lf 6376054815)) (node (lf 925761) (lf 8707754990291166740488) (lf 925761) (lf 925761)))) (node (node (node (lf 4899086345) (lf 3359031) (lf 9002749776382260445198) (lf 4899086345)) (node (lf 128104447385737) (lf 94566456066064) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 8855337970971087274030) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388489) (lf 90170356006948) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175854089) (lf 3424633) (lf 1107967979624726550) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 9297933718055750565916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755344) (lf 9298167919530025418806) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211025) (lf 108862053679174) (lf 7584211025) (lf 7584211025))) (node (node (lf 5972860937) (lf 783718705078321192) (lf 1107986671322202160) (lf 5972860937)) (node (lf 93696104730989123407855654) (lf 7379517371482252951582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 6124958618387998687240) (lf 7986815065) (lf 7986815065))) (node (node (lf 99517413531813) (lf 112161125810252) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575917) (lf 9298122875837170237480) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 1130493675953225742) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293449) (lf 9003074032256896827400) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 7969633027961332547596) (lf 286725)) (node (lf 6641602578041397330052) (lf 1135024762163740739) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094009373) (lf 9298239969427482083368) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 1130504671069667342) (lf 843811) (lf 843811))) (node (node (lf 92368171745412) (lf 3391803) (lf 972855590743572494) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 95665967710224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532535098593320968) (lf 918829989951537198) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1049465172316979368) (lf 1062939682415673380) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398541) (lf 3416479) (lf 9076897045045469675542) (lf 44533509398541)) (node (lf 35737416622125) (lf 8264925057125391384604) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990867) (lf 7527172407557188288576) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1130531063107223622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261056277933637652) (lf 1134999476013858856) (lf 127550328799280) (lf 1261056277933637652)) (node (lf 135802102669491) (lf 9297978755151535980574) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 1130493675550572552) (lf 778323) (lf 778323)) (node (lf 958521) (lf 8707502788712033533960) (lf 958521) (lf 958521)))) (node (node (node (lf 872488965) (lf 3375389) (lf 747674507178983436) (lf 872488965)) (node (lf 127005338443943) (lf 711654505045000208) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 7896026213243641315372) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 1130494775867523092) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3408201) (lf 738671705970737172) (lf 1155085)) (node (lf 26941055131661) (lf 1080969471201902608) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925323) (lf 7896071253637961613364) (lf 1925323) (lf 1925323)) (node (lf 110016824881924623630434348) (lf 1130531060959739942) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1220629) (lf 100066497314832) (lf 7305739405685070168100) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 7896071240443822080028) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2007189) (lf 9298167925027583557696) (lf 2007189) (lf 2007189)) (node (lf 7986896947) (lf 138004682096720) (lf 7986896947) (lf 7986896947))) (node (node (lf 10478164998020038606860) (lf 810743601377476654) (lf 1107994367903793222) (lf 10478164998020038606860)) (node (lf 1515577) (lf 918821193858514974) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 6789140484234552836104) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3309861) (lf 972854491232206860) (lf 1105927)) (node (lf 31339370061863) (lf 900806791724777488) (lf 31339370061863) (lf 31339370061863)) (node (lf 1876173) (lf 9298077842039919706156) (lf 1876173) (lf 1876173)) (node (lf 7986815079) (lf 1130538756333289492) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3473755) (lf 9076861015148939018260) (lf 112711552835717)) (node (lf 129753983303844) (lf 1135024762163740688) (lf 129753983303844) (lf 129753983303844)) (node (lf 15906480269) (lf 9298122882434240004148) (lf 15906480269) (lf 15906480269)) (node (lf 139104127393965) (lf 118757658394672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 864776894858919964) (lf 8560262117887677497380) (lf 3691241495)) (node (lf 31339638464533) (lf 963856090620674076) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 9298239987019668127816) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 1130537662458789992) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014031999119) (lf 864791194952532022) (lf 1071986461069115472) (lf 105014031999119)) (node (lf 101717107974313) (lf 774711503340535848) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810637) (lf 1130493675819008012) (lf 1810637) (lf 1810637)) (node (lf 1040481) (lf 1062924286098276360) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 8781325797102559870990) (lf 11208351879)) (node (lf 89462576903014139050622984) (lf 92367432777744) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14430036103) (lf 7896026214343152943150) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3342701) (lf 82468741185558) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 7527028272577902870556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 9298059833138968330294) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 972878684984377400) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 900806791725080606) (lf 1044926379995037734) (lf 963870386419851410)) (node (lf 1098979476296319140) (lf 8264916051025648255006) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288983) (lf 9298239994716249522262) (lf 6510288983) (lf 6510288983)) (node (lf 135805928128694) (lf 630578717843881992) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 9298023796645367906344) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1062934733606715404) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1062924286098538504) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 666609716033650700) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1080987063388209219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 137998239399950) (lf 1925349) (lf 1925349))) (node (node (lf 109962438189190) (lf 3522875) (lf 891790796914212878) (lf 109962438189190)) (node (lf 3020251147) (lf 1008905279020367888) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906183) (lf 8855446057362144362542) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 1130538757407031332) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 747687703466000420) (lf 10035389090457605750796)) (node (lf 62125695688745) (lf 7896017197248293535772) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777875) (lf 9298059838636526469184) (lf 1777875) (lf 1777875)) (node (lf 7584161873) (lf 1130534361642156102) (lf 7584161873) (lf 7584161873))) (node (node (lf 237595) (lf 810742495423397932) (lf 1108004263508508720) (lf 237595)) (node (lf 101717107859607) (lf 8265006123018195828766) (lf 101717107859607) (lf 101717107859607)) (node (lf 614427) (lf 137997836484616) (lf 614427) (lf 614427)) (node (lf 860249) (lf 8559955857719852957704) (lf 860249) (lf 860249)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 972854491231944716) (lf 2483134469)) (node (lf 127005875364007) (lf 819740897712504848) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1130504671472320532) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3457357) (lf 828743699055116308) (lf 42333143932939)) (node (lf 59926403915789) (lf 963880277192015888) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 864790092957876276) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1130534359494672422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3557007381) (lf 123151745310736) (lf 9076626836764408348708) (lf 3557007381)) (node (lf 3691421747) (lf 7527172387765978988572) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1135012667670364224) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 1044953871208480856) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 1080959579020197934) (lf 8707908146763358076998) (lf 121506572181645)) (node (lf 4362543159) (lf 963857190132301854) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 1130534357481406472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 747672308155727880) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 8560262104693537964044) (lf 4764803079)) (node (lf 57728185999399) (lf 1080950779503951888) (lf 57728185999399) (lf 57728185999399)) (node (lf 47833655336967) (lf 963864886713696300) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927719) (lf 85222217875478) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3408225) (lf 7305649325995941199894) (lf 918828891447050372)) (node (lf 1433647) (lf 123153758814224) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 9298239976024551850036) (lf 16040681615) (lf 16040681615)) (node (lf 9298226494919463764140) (lf 129752774836272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 30238650327059) (lf 1008895937198424092) (lf 9076861023945032040484) (lf 30238650327059)) (node (lf 93091568025198314593337380) (lf 1080949680932519964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 8855401037858544992332) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 1130534364192292972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15101075615) (lf 100066497904694) (lf 8707908156658962727000) (lf 15101075615)) (node (lf 101717040857256) (lf 8855220874082240544808) (lf 101717040857256) (lf 101717040857256)) (node (lf 14832738461) (lf 85221546786828) (lf 14832738461) (lf 14832738461)) (node (lf 8523620417) (lf 828737103596027912) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 6789140487533087719438) (lf 13356032135)) (node (lf 92919941079177) (lf 864785690750451728) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852103) (lf 819750798149206062) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 747687708499165220) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671480967) (lf 3309935) (lf 9076626829067826954262) (lf 10671480967)) (node (lf 131403384971407) (lf 6641602571436743295004) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 8855355989767643299894) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1062950677531951160) (lf 1974385) (lf 1974385))) (node (node (lf 1543675913) (lf 1080953531370700830) (lf 8707908129171172032550) (lf 1543675913)) (node (lf 1499191) (lf 783713205037154334) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1080987064327864416) (lf 6510288969) (lf 6510288969)) (node (lf 974965) (lf 7969624018563054534664) (lf 974965) (lf 974965))) (node (node (lf 29140078370853) (lf 963880277192015939) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466523) (lf 8855337967672552390696) (lf 1466523) (lf 1466523)) (node (lf 6510338129) (lf 1098963530625744908) (lf 6510338129) (lf 6510338129)) (node (lf 3449251) (lf 8560262102494514708488) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 675616915288408076) (lf 1138823)) (node (lf 56628540203047) (lf 123153758814243) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887))) (node (node (lf 80396297311661228071944203) (lf 3440961) (lf 1062927584633421838) (lf 80396297311661228071944203)) (node (lf 11745468587) (lf 918834384642424848) (lf 11745468587) (lf 11745468587)) (node (lf 14564270217) (lf 1080959576537169966) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 1130504672680280102) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 828752495148138532) (lf 82814444134824463330082835)) (node (lf 62125695672361) (lf 7379517370382741323804) (lf 62125695672361) (lf 62125695672361)) (node (lf 1810649) (lf 8855355995265201438784) (lf 1810649) (lf 1810649)) (node (lf 111225344864161882050265136) (lf 1130538759688732742) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1286299) (lf 900814488306475052) (lf 9076689898154307928120) (lf 1286299)) (node (lf 135801968418967) (lf 7896107270340352737310) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635)) (node (lf 13872483031964266987576) (lf 6789077433839769534472) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1107962482066325516) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1008892084880637968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953567416) (lf 7896107278036934131756) (lf 12953567416) (lf 12953567416)) (node (lf 16443613413) (lf 972862741596012564) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3359063) (lf 891794095449096212) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 109959619084304) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 8855337974269622157364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 101158828245019) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 10939777040) (lf 8707755005684329529380) (lf 99516339626117)) (node (lf 12148170899) (lf 900805695837372444) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 9298077857433082495048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 1071975468972752984) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 819754099167117364) (lf 9076870049835984470086) (lf 10551960965571011592206)) (node (lf 466999) (lf 9298239963929923944478) (lf 466999) (lf 466999)) (node (lf 6510321693) (lf 1130538755527983112) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 8560036922513145774088) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617434119) (lf 3457321) (lf 6051198666989325418510) (lf 2617434119)) (node (lf 57727649128485) (lf 783718697226534928) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821732469624815622) (lf 9298239971626505338924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 891797948437413910) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3162467) (lf 8781388851895389683734) (lf 1171471)) (node (lf 26941189316623) (lf 6198817663272125448220) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 7896071254737473241142) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573222) (lf 134150821412912) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118208171532435) (lf 85770363232284) (lf 972868784883105830) (lf 118208171532435)) (node (lf 101716973740197) (lf 7895963155152276619294) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 9298167931624653324364) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 1130538762238869612) (lf 7986798647) (lf 7986798647))) (node (node (lf 123158188507292) (lf 918839882200670272) (lf 9003074085033454960744) (lf 123158188507292)) (node (lf 499763) (lf 810740300359565352) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 1130504670935449612) (lf 8523620447) (lf 8523620447)) (node (lf 8389533793) (lf 891787498379329544) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4899020807) (lf 3424565) (lf 8560027918612425900046) (lf 4899020807)) (node (lf 128104447402121) (lf 1008900880973791248) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 864786794422992942) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 828752501791981604) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3277173) (lf 972859988790345750) (lf 9346855575561)) (node (lf 131404458745999) (lf 7895981168451274506268) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 9298122883533751631926) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211049) (lf 1130537659237564472) (lf 7584211049) (lf 7584211049))) (node (node (lf 5972877321) (lf 89620801896478) (lf 972878680487821360) (lf 5972877321)) (node (lf 30239992635415) (lf 8264952079822667284510) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 630578716434595848) (lf 14564384969) (lf 14564384969)) (node (lf 974953) (lf 9076428662987640897544) (lf 974953) (lf 974953))) (node (node (lf 88255274378863047984037892) (lf 1008918477656555596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056347) (lf 918826691416653864) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 698140415144149006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 9003056017858387312648) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 738667310071709708) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 131952335110256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 8855247897879028072492) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1107970730014720014) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3227975) (lf 675621311187435540) (lf 11476787339)) (node (lf 15772016811) (lf 900825483422728208) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 8855256909476329340980) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 137999850012710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 94568939094032) (lf 1044925280483147812) (lf 12013723795)) (node (lf 35737416572945) (lf 8855256896282189807644) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777813) (lf 8855401031261475225664) (lf 1777813) (lf 1777813)) (node (lf 16175186156) (lf 138004279394384) (lf 16175186156) (lf 16175186156))) (node (node (lf 1286173) (lf 1080958476085649452) (lf 972886377069412422) (lf 1286173)) (node (lf 9076653869361651925142) (lf 900806795349000222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 137997836746760) (lf 1827019) (lf 1827019)) (node (lf 1007723) (lf 9002686722688942260232) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1155205) (lf 3178789) (lf 9076626823570268815372) (lf 1155205)) (node (lf 26940786663461) (lf 756691601501437968) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679561) (lf 900814491930394668) (lf 1679561) (lf 1679561)) (node (lf 16443547813) (lf 1130533258775068692) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 3539287) (lf 972858889278717972) (lf 112710479093899)) (node (lf 130303739125925) (lf 1135019264605519888) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 8855355988668131672116) (lf 13758980237) (lf 13758980237)) (node (lf 132507057627309) (lf 108862053597232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1062939679261327396) (lf 1237015)) (node (lf 16308920467) (lf 9298077833243826683932) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 9298122893429356281928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798452) (lf 1062977065811017832) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671546511) (lf 1008905279020490804) (lf 1108004263508508752) (lf 10671546511)) (node (lf 466997) (lf 7379472340983537303592) (lf 466997) (lf 466997)) (node (lf 1843421) (lf 698139315498287116) (lf 1843421) (lf 1843421)) (node (lf 8523849841) (lf 891787497708060680) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 6051207674188580175886) (lf 10134560903)) (node (lf 31339370061833) (lf 963862685005709328) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 810743598894448686) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1044920335768289302) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3228009) (lf 7305658333195195957270) (lf 81604190059559036492267526)) (node (lf 61026049810471) (lf 7895918118056491204636) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528078) (lf 864791192469504054) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 891813891691561016) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 828753596270444582) (lf 118209782210711)) (node (lf 134702591025317) (lf 6715389548831227346974) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1135019264740130892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 1108019659154571380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 1008911876090257472) (lf 9076897092324469669996) (lf 303139)) (node (lf 1007679) (lf 819747499614322728) (lf 1007679) (lf 1007679)) (node (lf 8523603999) (lf 972862741059141644) (lf 8523603999) (lf 8523603999)) (node (lf 794689) (lf 9002902895471056437256) (lf 794689) (lf 794689)))) (node (node (node (lf 4899282953) (lf 3408183) (lf 9076536752677232869390) (lf 4899282953)) (node (lf 128105521160329) (lf 900815587817930768) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 9298059828740921819182) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 137999715794980) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898505) (lf 3449251) (lf 9076770944255903072278) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 774704906270769180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078722576) (lf 1008906380545622070) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584210993) (lf 138001997496390) (lf 7584210993) (lf 7584210993))) (node (node (lf 5973155861) (lf 864783498371137576) (lf 108857020432432) (lf 5973155861)) (node (lf 93696104730989123407855638) (lf 7527091324072197799966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 698139315229851656) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 639585917098639368) (lf 7986815033) (lf 7986815033))) (node (node (lf 95119098552453) (lf 112158642372675) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575901) (lf 963862687690440744) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 747682759824424974) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 9076861008551869251592) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 6124985642184786214924) (lf 548869)) (node (lf 8412526040113757855906) (lf 117656200593475) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107757) (lf 1080956278002286632) (lf 8389107757) (lf 8389107757)) (node (lf 876579) (lf 891797947900542990) (lf 876579) (lf 876579))) (node (node (lf 109960357789828) (lf 3440955) (lf 1044913185855242254) (lf 109960357789828)) (node (lf 1044936279962452104) (lf 900818886352863248) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564270279) (lf 8265105211006091182126) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 1130533259848810532) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 44533509398537) (lf 3473789) (lf 747687701318516772) (lf 44533509398537)) (node (lf 26941189365777) (lf 783712105525526556) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728659) (lf 7896107289032050409536) (lf 1728659) (lf 1728659)) (node (lf 7584194641) (lf 1062958374113345606) (lf 7584194641) (lf 7584194641))) (node (node (lf 1261056277933637640) (lf 92369916510248) (lf 129749620490288) (lf 1261056277933637640)) (node (lf 105015777091751) (lf 819742002056183838) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 747682759421771784) (lf 778315) (lf 778315)) (node (lf 7852597337) (lf 666607514862911496) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 828739301008605196) (lf 1409359877)) (node (lf 100616656707719) (lf 756690501989793808) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 85222083657748) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 3457353) (lf 7305649324896429572116) (lf 15944059559947)) (node (lf 26941055082509) (lf 1135012667535654928) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 8265006135112823734324) (lf 1663115) (lf 1663115)) (node (lf 110016824881924623227781164) (lf 1062940781927301158) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1946329107) (lf 105564055535632) (lf 828752496758816804) (lf 1946329107)) (node (lf 91882494649641645491159056) (lf 8265006121918684200988) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098999269854691476) (lf 1008911878103760960) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577896691) (lf 134150821412944) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 819750800632234030) (lf 8560262136579375169606) (lf 85837127663780156267462668)) (node (lf 35737953558581) (lf 8265105202209998159902) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1062934733338279944) (lf 1728667) (lf 1728667)) (node (lf 8389566573) (lf 738665111048454152) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1062926485121794060) (lf 1006706695)) (node (lf 26940786663433) (lf 918821190502694928) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679493) (lf 918828890439909420) (lf 1679493) (lf 1679493)) (node (lf 7047274567) (lf 738675561106538518) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552966797) (lf 3539291) (lf 6125057705276382412822) (lf 112711552966797)) (node (lf 129753983303820) (lf 117656200593424) (lf 129753983303820) (lf 129753983303820)) (node (lf 1062970472097464460) (lf 8855446060660679245876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 138003205521456) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 900805692213452828) (lf 8781623046772594769956) (lf 5838725143)) (node (lf 64325255864357) (lf 8855446047466539712540) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653084887) (lf 1080973870188331080) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664461493) (lf 1108013062084804712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140077751713934) (lf 1008906383028650038) (lf 1099008059235991632) (lf 8191210140077751713934)) (node (lf 106115288719529) (lf 6715398561528040243240) (lf 106115288719529) (lf 106115288719529)) (node (lf 2072797) (lf 747682759690207244) (lf 2072797) (lf 2072797)) (node (lf 1040449) (lf 1098953083654111240) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9076473702282449567758) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 783720896249823248) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023044231) (lf 8264961095818015064110) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3162479) (lf 972859988790083606) (lf 10671480971)) (node (lf 91277957943850287122137102) (lf 8264898035527627112476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388905489) (lf 900819989488533558) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 1130522266074546232) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 918821190502998046) (lf 1062940778772955174) (lf 963870385950048390)) (node (lf 1098979476296319124) (lf 774706005782396958) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401673) (lf 1080981566769725526) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 6789032397843495747592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 105564056043584) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 864783495888109608) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130533258238197772) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 1071931485487497224) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 7969660049559096819724) (lf 1138821)) (node (lf 1368103) (lf 1135030259721961507) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 972862741193359374) (lf 1990885) (lf 1990885))) (node (node (lf 109962438189188) (lf 3350935) (lf 9076689875064563744782) (lf 109962438189188)) (node (lf 7181017131) (lf 1080962874132037648) (lf 7181017131) (lf 7181017131)) (node (lf 119310502125705) (lf 9298167915131978907694) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 91269867372582) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 7969741127546529169444) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 8264952078723155656732) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443449555) (lf 900825487046672448) (lf 16443449555) (lf 16443449555)) (node (lf 7584161841) (lf 1098987171132375110) (lf 7584161841) (lf 7584161841))) (node (node (lf 253979) (lf 819749701120606252) (lf 1108013059601662000) (lf 253979)) (node (lf 135802102669479) (lf 9298023791147809767454) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 828747552714588168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 860217) (lf 8707529810309797806088) (lf 860217) (lf 860217)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 1044912086343614476) (lf 2483200005)) (node (lf 127005338427527) (lf 900805692213133328) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 891797948303196180) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740152582149) (lf 3490125) (lf 81369229557780) (lf 24740152582149)) (node (lf 90671650296583557193433100) (lf 1008916274136809488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285802504266) (lf 7527172400960118521908) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127639725) (lf 1130537658029604902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626131) (lf 131952334995472) (lf 891802891542118436) (lf 99516339626131)) (node (lf 3557187603) (lf 8265042150715703230492) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 7896125307828606435400) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880243) (lf 1130531064315183192) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 1135002774548742190) (lf 9003056051943247773766) (lf 990878240020267148)) (node (lf 4362543159) (lf 8855446048566051340318) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1098963530357309448) (lf 1810525) (lf 1810525)) (node (lf 139105000128748) (lf 6789149491433807593480) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 9076770938758344933388) (lf 1543626759)) (node (lf 57727112241161) (lf 1134993975837704208) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 8855446056262632734764) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 82471626866710) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707914) (lf 3440993) (lf 738672807629848598) (lf 918828892453707914)) (node (lf 26941189349415) (lf 1135039055815114768) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040845511) (lf 1080962875072053300) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 138004547862576) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 1008892084880957468) (lf 9076870031144286797860) (lf 47832446984211)) (node (lf 93091568025198314593337364) (lf 1134992876461064220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 9298122895628379537484) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1099008061853302892) (lf 2023543) (lf 2023543))) (node (node (lf 15101075613) (lf 900825489529700416) (lf 9076843038133824847960) (lf 15101075613)) (node (lf 105565532897448) (lf 783718702595293224) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353181) (lf 76974068727820) (lf 16980353181) (lf 16980353181)) (node (lf 1024113) (lf 8560117987306438590472) (lf 1024113) (lf 1024113)))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 7305649321597894688782) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 900814488306286608) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 7379562416274619760686) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161833) (lf 1130494776941264932) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745222791) (lf 3342703) (lf 891795194960723990) (lf 11745222791)) (node (lf 105015105872015) (lf 6715389547731715719196) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 918834387998048310) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1130533261190987832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825393685) (lf 1080950779504255006) (lf 8781695105466144456742) (lf 3825393685)) (node (lf 31339772698647) (lf 6715425577628246376478) (lf 31339772698647) (lf 31339772698647)) (node (lf 794713) (lf 1135030259856408672) (lf 794713) (lf 794713)) (node (lf 7986913385) (lf 8559919828922833928200) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078338053) (lf 1008916274136809539) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056371) (lf 9298059825442386935848) (lf 2056371) (lf 2056371)) (node (lf 6510321753) (lf 1130537656284774412) (lf 6510321753) (lf 6510321753)) (node (lf 3482023) (lf 8707836055084459556872) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 9076473701182937939980) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 123156242088032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3473729) (lf 8707908115977032499214) (lf 9597722763)) (node (lf 11611234443) (lf 963870381587218448) (lf 11611234443) (lf 11611234443)) (node (lf 15638012041) (lf 1135002772065714222) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 891803996086911014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 89620801110032) (lf 891802890870849572) (lf 10134659219)) (node (lf 35737416605713) (lf 7527091322972686172188) (lf 35737416605713) (lf 35737416605713)) (node (lf 16443482329) (lf 9298077853035035983936) (lf 16443482329) (lf 16443482329)) (node (lf 132507192107241) (lf 118757658394704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302683) (lf 918828892922937388) (lf 1044936275599687736) (lf 1302683)) (node (lf 135801968320663) (lf 8265042151815214858270) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 74772159619080) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 7305586267904576503816) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1122437) (lf 3473695) (lf 828739302619283468) (lf 1122437)) (node (lf 8486322021408760414342) (lf 1080949679992307728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 1941733) (lf 1044920335634071572) (lf 1941733) (lf 1941733))) (node (node (lf 42334217805837) (lf 3408215) (lf 8560181044298291658772) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 963882476215304208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153036) (lf 9298059832039456702516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823917) (lf 101165472088112) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537312389) (lf 8456265744) (lf 9076689887159191650340) (lf 10537312389)) (node (lf 16308936883) (lf 7896125283639350624284) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 918844283602698312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 1130537661385048152) (lf 7852679221) (lf 7852679221))) (node (node (lf 10551960982613777399830) (lf 864790095440904244) (lf 9076897071433748742214) (lf 10551960982613777399830)) (node (lf 4362543157) (lf 1080950780444147742) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 639588114712608780) (lf 8389369933) (lf 8389369933)) (node (lf 8523800687) (lf 8707610875103090622472) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 666610813397794830) (lf 4764917767)) (node (lf 31338833158153) (lf 810740295393411088) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 1080958477025542188) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1130512368188047382) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 3309923) (lf 9076536757075279380502) (lf 17043571204103)) (node (lf 61026184060967) (lf 6346391615862070296604) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783528134) (lf 8265006136212335362102) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503521126143666995246) (lf 138005084799024) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 756694358199435294) (lf 1044926379994775590) (lf 118209782145171)) (node (lf 134702591025331) (lf 8264898036627138740254) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1008918475173527628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1130537662861443182) (lf 7986667575) (lf 7986667575))) (node (node (lf 123158188507292) (lf 963875884313002048) (lf 9076861061328427384936) (lf 123158188507292)) (node (lf 499755) (lf 8264961092519480180776) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 891797947766325260) (lf 6510338079) (lf 6510338079)) (node (lf 8389533761) (lf 7969885227341442498568) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1140924421) (lf 3473717) (lf 8707601871202370748430) (lf 1140924421)) (node (lf 101716168319113) (lf 1080958476085461008) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 7527172397661583638574) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 891802896575283236) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175854093) (lf 3252619) (lf 1044917583902015510) (lf 26939175854093)) (node (lf 855780147877691534) (lf 8264916049926136627228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396644407632368042000) (lf 963870384271835190) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856913489) (lf 1107986671322202139) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5973155863) (lf 86869874860062) (lf 1044936275599491120) (lf 5973155863)) (node (lf 65424633159703) (lf 8855247890182446678046) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 698134917183275016) (lf 15101272265) (lf 15101272265)) (node (lf 974937) (lf 5534662808028219293704) (lf 974937) (lf 974937))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126004372394033306) (lf 8265105207707556298792) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101321433) (lf 1130485979371716622) (lf 15101321433) (lf 15101321433)) (node (lf 3211529) (lf 9076842994153359736840) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 7969732107153134878732) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 131949851967555) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 810742499382820908) (lf 8523341855) (lf 8523341855)) (node (lf 1089999768121016482) (lf 1130538755930636302) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 13624270987) (lf 3293511) (lf 675621313334919188) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 918839882200645648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 9297978767246163886132) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 972868789379727398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 94562496643088) (lf 1071946878650023972) (lf 14161207443)) (node (lf 62125695639569) (lf 9297978754052024352796) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443449493) (lf 9298122889031309770816) (lf 16443449493) (lf 16443449493)) (node (lf 16175186152) (lf 129752774836304) (lf 16175186152) (lf 16175186152))) (node (node (lf 10478020865789331144716) (lf 1135001675037114412) (lf 1044943972181082182) (lf 10478020865789331144716)) (node (lf 9076626847213796245654) (lf 7896125284738862252062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 972862740790706184) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 9076473698983914684424) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 891789697402585100) (lf 11074183301)) (node (lf 31338833174565) (lf 774706000279355408) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369609417) (lf 7896125292435443646508) (lf 15369609417) (lf 15369609417)) (node (lf 1876133) (lf 1071941933398343700) (lf 1876133) (lf 1876133))) (node (node (lf 112711552835723) (lf 3359067) (lf 1044916484390387732) (lf 112711552835723)) (node (lf 130303739125901) (lf 112158642372624) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 918833288486420532) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 138001997414448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563219) (lf 783715955829489692) (lf 1071946878650286116) (lf 2080563219)) (node (lf 8929043885775664726162) (lf 918820094346887196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 963880279876485192) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549875) (lf 1130533264412213352) (lf 16980549875) (lf 16980549875))) (node (node (lf 12819095703) (lf 1080962877555081268) (lf 1062977062656868432) (lf 12819095703)) (node (lf 532537) (lf 7527046293573482151976) (lf 532537) (lf 532537)) (node (lf 15101305037) (lf 1130484879725854732) (lf 15101305037) (lf 15101305037)) (node (lf 8523849825) (lf 74772159791112) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 675618012652552206) (lf 11208302727)) (node (lf 57728186064937) (lf 1008898681950502928) (lf 57728186064937) (lf 57728186064937)) (node (lf 127008023060679) (lf 7084369475098456277038) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1130531059885998102) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 8560036930209727168534) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 7527172402059630149686) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192090799) (lf 1130512370469748792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145159) (lf 819744752982736926) (lf 8560118003799113007142) (lf 118209782145159)) (node (lf 134702591025301) (lf 7379472335485979164702) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 8855446079352376918102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 1130538762775740532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 417835) (lf 7379562412976084877352) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1044912086343442444) (lf 15101321431) (lf 15101321431)) (node (lf 7584096321) (lf 9076689871766028861448) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 747675606690611214) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 963865983540641808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 900815591442022446) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 972867689868099620) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44533509398543) (lf 3187075) (lf 9003056025554968707094) (lf 44533509398543)) (node (lf 1071961176664227982) (lf 6715398554930970476572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 101553901350691461164236816) (lf 9298239977124063477814) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856716849) (lf 972886381565771846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5973155849) (lf 1008898681950502947) (lf 1062958370958917680) (lf 5973155849)) (node (lf 93696104703966975552176150) (lf 7896026205547059920926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 698140414741495816) (lf 761931) (lf 761931)) (node (lf 7986683961) (lf 6789041405042750504968) (lf 7986683961) (lf 7986683961))) (node (node (lf 125905692598437) (lf 1008923970718318659) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074925) (lf 8855446054063609479208) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 1130494775464869902) (lf 876645) (lf 876645)) (node (lf 3457291) (lf 6051171644292049518604) (lf 3457291) (lf 3457291)))))))
set_option maxRecDepth 524288 in
private def p36895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e29a2c81710654d0e14e83f6a683196424684690a9a4c8699690ce8a2744f489d912f0a264c8489d533f82e6433a99ec1df0ca6087299dd29d22194ce632d925ea66f1de48a15321a65e4c848a193358c9e4a8a990d321221a0134997807f0ff623244379335219e4cdc1c78173224d4cde32d81e5046e08e413982cd22324ccc89353358cb6079492f8397224e08e4166911926671c24998c42f064d4c86026932f264201fa997c02726554cb60b6932b8a3a42a2994c02725454c9e0de90708a2744e43c891270a26443432d931c8a2744e48978513263644643c891270722194c0ef804d086e05ec2b590a908aa48c444f81bd119241c4427932585aa086a289d12f0ca6077c89c804d22864c5c44f88c9109e08741b6837702f6433c85481172462059c0e085130aad4c8e44f930b04354c863fe931f911e228494e531da4be4c6e0ba90cea63305fc8935317886e193c2958454a62b1e048a053138722153c3b253118cba4c3e3c0930da47e4502985c8c9109d4c263ba91428a93186437545438a92150c2d6530791ea001e93a88d8800b01a4886806b225e194c031907100060004002800705aa4b9410d81b110a2223c45084550a5214ac0b293058722450a303c6070c024c0e16b821aa6031ff42afc88f114223d2228c43708a115762ae859b0abd4bfe39392fd8c76187a97dc03925f306a495452d986ee4b6297bc029004a407297ac64f0a661152979c8c90ff54bc602e808aa5df198c1d0c06108d10e7e1cf83e307414bb60188768a5d718bc34252e9809e024c00552d983be4b62973c03500c2022a972c1df05aa086c06e92e390964b8647b880aa5bf153423452dd802200340b052db801a058a96cc64900aa087296bc27d25ab126404752d38bca11642ab521b80da486a0b4c031010a0054066416582d2005c0b252d1893e1362967c11702754b36483885d91e2217204fc4df09ae027c07952cb85160b92964c63f04194b1e28985aca58b1a3c37552c3812e0322960c727257f18ec3a652bd87160e141fb52bb884e0e6295cc60b256f183437552b5816a2ce2470c88f11c1484631b9210a56723fc44d88f483eb077401682ad03e94ac609c8366a55f025c0794769812e03323b2c7650c2a1da2956c1e50cca08e2913c423244d22361f08899111924461be891110ff23f443f52ab858a0b2c14b80caa553025c06552a783360654065518d8a0a1cca8bad17523194a960f3829700414a8e0269288a5430dc410e529f8032187a94ec65311eb10dc2294843886e016422a473d8c5607e439e884311d623d294dc33307ed4a661f882c2a52f0794330861ea52b23543fa527d88e249f2949c5e109b14a46138866100be08d27bac105020e3dd241fc07f107e24043fb486d91ee21b2947c67304364a3646a88d8a50b23fc434527da4fa4a1403f528ba4ea22c2944c43708a64a1e03f889b250b23fc3fa52838ede3caa940c47d08de365293fc29505ed1cb630f87a10e5a16b293ec43703be211c44d821d0eae115293dc1dd005a189c0fc527989261a0293bc6550d0523ee005883d11fe1f823f6c7ed11f5113e21b844ea4eb23fc44d527383ba07d2938c05d010d1ca63d08728a4df200c42047298e5216b2936c295013a03ca069c7490f61033e067800f01a549ae275810c8aff063c20b8145036d12e63a2873f0c3d12ce259857f097149a629c9267a42e20d2932c7cf0f7635b23ebcbb30f7a2eba3e5c7cb1a4e348c3de8d248f971f2c6b687c11ad51f2e3e587d71add1ece2e587b2a4c71e7c3d887b30e4e18d430f526183c600d431e835d04ee082a047c08f001a02323f3c00b0fce1f92410c8fd104146368c591770efe463a8bad26122ea1df48c652618f261dec8bd525f83ca0e341398236a4bb189c0fa525b8a9611a2290c5110a4216b292cc09d05d203ca92bc33b07ed49562e284c6a4a70ccc1cd5251837a03cc00d8162a49f123438f41af832a06ba926c11702cd492e0f180430041492628185aca48f17142d648e791fe239a70bce191c2e16b2922c63f00861122921c1bd02c2006c0795241920220fa91fc7270ecd48f608c83f68147066c051523b8cbe199c17c52398f921efc62a522b83fa0082418d22b106148de3328236a46b079411c5233823a0582918c11702c148be24f84dca45b03c417e522b921e232a914c13702620082913c29505f948961d28434a44707943338238900723dc40148e391ee238a910d2211ad61af462852218d721b14627521f8b8248763cf87b2a437199c11b48b5921e22d290cc817119921664828858a42f1fb445c521590ea23f4414521380f23e8a908c68f0d91483e3f6887f06f9483614a82f8a417195c3404689852a1b0c0ff82c48d0f1a1c3058688921347a448452098cba1d8a903c1e703d20fda902c295058d480e3cf86c50f69480620691f48fdf1fbc40a810c904f224c40bc905104d1fc63f88816a3ff07ec1614873920a21ca8fec35523f147ee19991f9852a0fda8fbc18d0b76068a3f9c7f3116a14e28fac32d06f947ce41e88d591fe211a3f1c7e311aa1822432c8f110c921864878860a3e3045c01051ef8a06149a8f6c90f106147ae489883991a620e2486c90f121947a63f8882ca3cf063405881a523cb04348f1c827120a20428f0c69707e216b28efc4a509ad) (ReplayFast.packedGroup 6 0x115444f88c9109e087c1bb91430cae144a002d13b011a44bc9a3910d0ca63e9c98293772232018c8388045048e03ec992884711fe1fd403f932f000a44e2992c1df048e4c929bbd0cf266f4cdc7d353718bc217ea9b6c7270ec14d1e7d38069219e4a840349320a60b44bc9a3912700ba433c982805f221a016c838805d219e011473e8e7b0932023c11d937126f644648a180f726da40729b8c05f221a449c02e90cf06de016c838911915260b541de8a7d150e0ccc95d5347a24e3e9c9a39327a6e2449a985c62d0d1e1c5c36542e986de4cf2046d13b05d23e9c0468491275e1244893930b25be44e49d98086a617433c8938491269d1fee0198086811b1fec1748fa7227644bc046827d010a4c9c99c910d26164462993c2e91f4e44ec3fd808d04fa021401990a925ae44e40b890ce811b44bc89393ab224e02348678437047609d4886911903be0164329930b010e12649cf937708aa227c464884f267a086c1b682d5264e48c29bbc529221a016408b937702cd4e7e89393b122714c2e329805903be003c0088031203a03dc83881bd01e6058494e82cd06da4c2c44f408da76e4e7c04653b780ae10dc11d8275221a194c1b7933d10a2223c45084550a5a44e424c934fa76e021a3fdc2e91f4e44ec9a787faa76b079490d534f8cb2124423493b525be155489c91432776449c13e92eb269d4eee32c849108d24ed42aa914325be1dfc89c53b5a76a4ee613e9354a76b433c8939305224e433c248925b276a022c9dbc03302de42a29dad0cf224e450c1b98275073e2a4a9c3c059270d4ece01993b182fa42a298fc059263e181a9cfc499260b05dc89c47fba25e10dc1748fa722764e7c13e93b1219e4ce488680590ca64ebc24c9139010a00440189305203a115444e88f710161fec96e81b1037a41c488c809305aa03723fdc3910ff54ec613e93af093244e49d4c17127514eb69d6889ca75f09f404753058a5214ac9828166a75b23dc40580dca5d30aac89e47e58ca601640ef843701260b5497487eb0fd21f9444788c912022284427880908aa087c0a880dca73f44bc893939f2757023c24c913902fa4ea685493a7806602129cfd127047609d4886939f093244e43298059086e0ed42b5933d263a11529cfd127010e0ed41de8033273e2a4a9d2c0df25c22272985d30b043d4e8e32b8682a743168c2ce8556a73f2a1c1998362a73b4aec21383eb05ed4e6e0188084a733086c1939285a50a211a9cbc65300b2157a9cac031010d144e24b925e85d344ec1748512a7270dbc10e536f807a4dba9c8d10d0abe4cf29c7c3c903a14e362a7839102c94e2e1af83d0a7130e441e75387a62e4c7430353858b7a07042fd460783be181a9c1c1a901954e063978762a6ff14a43b242e980f20ba49c0901c85d34dfc88c82e9225e39f473d9383219e132c26892df227205ec8548631007a122422484c3258d4b7e32c92dea707196473e8e7b02ea05b489c90a9091a4be4234849f09a214fc28c85aca5bf123496f5381820244629bfd07101f644629bec6bd0e394c6e30b802085d30ba498d910ca6f710dc1bb92f5267a4c76985889ea6374c6c8a1931d22314dde1b6931f26794c760ef864f009a03ec8389377113e2324427933d04360db41bb82cd2486433a174d11901f641c432d931d0cb6079473e8e7b26e2449c1398235046e109c174937987060fda9bbc64f11e94dd6316803d09124dbe2628448a6a3130c25e85aca69718c49a8531ba23203ec838931b225e496c89c931902ea433c2aa8391037a059298dd34b221a4dbc89c911901f60404838931b20394dce2f285aca6df4dbc88c537182f24caa98dc6530096077c98d82cd04364c7e98f8850a6374abc0de931aa6df040480e8e7d1cf64db63188493007a112426184bd0a1a16b42a3936b8bee15e292dc657091a496a9a5c1e50cae4d2c11b838f072e4cfc89353698c9623d297cc03901f64be48385367835200e4065534b84e6449c32b934b26cb1c9c9b1c78522814d2e9a587628abf157c4285361809a4c5a9afc72b07ed4d762fe92a28aa701fc0bf817502f6008c97b9127219e42a40d4835f259d144e89d85530a254d6e3b69140a6b305b4867535783ca08da98ed13902fe4c729aac6590912497e31886848aa7154c893925f221a4d4e1239118a69f1dc48a05341a19e4cde99692a182ea44e22a9c25d2231144e89d8513266e4d0489c85530ff71ddc8a146078ca24a822a9d34122721964316934f221a012c2a987fd0ff6223c46488ef109e122434086ed0e2e44fc88c864d0c0e0b5c36b535189121a029a7c65903ca4d248938273269b0e3c11b5337a27644bc99b912724be443499d8027265e42a489c852526a14cee32992a2a4bf079432d925f04e6433c11b838f22861ddc9969138a66f01343c89139265e01fc3fe888f11424cec3c89139266e4d2c0b98179219e42a42a7924ca6970e5c99f4513a276144c9a091392696443402585530ff62324427934f06da012c0ef865926a6450c328821b269a44fc16b9118a6a71d8c39393518f0645022a9c6591cfa39ec03f817502f6008c97b90cf21521224318844908d2140c29184bd0aa616b29a7c04b03be1fec464884f043a085c326913f269b134c83882d522314d2e9a091390cb24d2498ed31d224d4d269a0934782fe)) (q (ReplayFast.packedGroup 6 0x23fc0bf817502f61fd489390cf2152045c3c3914106be154c080901d007206a409d452b800a3e9c0df852b118605d4867806b02f642a4926839124b31dec8a1507183ca41c2441c0e9004114ae0028fa7037e158c335912f0936230c4418283000a098423f8be90a56450c29690cf0722158c0b28565270a2faa441c88302ea433c034838d2499486e296845491873e9c98c81be85df077c98141bf85de44e47d3921b215206fc2a69358837f3e9c89c81bf05de486c8548179224e05b4867832300d6198c1c883cd02ce48fc08e8368917314d42c788b911fa230a90dc51d227141c61c6921a91c3192499242ef85de44e22a3c10100fd0bbe73d912705de443489780051f4e06fc99b90cf0a8e4c22345c647260d151e02680050c8e09849c69389037a10b483880fb05aa1c3c9cc42efa25e3e9c026800508ee191c21b81bf04c2079473d91270a8e14a422a889f1136232447f886f0fea23848678069071a0bbc11b83cf046242a4330842d059a1a2c89f86f9064d39f6332934c8a8f39ec2a391269cf71e3c00241bf800a19ac14188e1219e01a40df87fd8cce153411cc48708d106fe002866b050e238486782831f4e44bc92c8575009a001423b838d00d2079473e8e7b02ce059408b811d21520bbc3fe81bf111e22849b4913f0cc208e417583f6a5430afc1fb5259809a001423b8647086e0e34950852908aa226c47f87f526560bbe026800508ee0e3403482611cfa39ec013807f01f641c40de92432466496417783f6a54305940de907101f62ab4549875722774c4c8a143238646450a470d32d1f4d1a2e02081e51cfa39ec07d810120e24074032809725f2008426184bd02364dca2a3c00526120014332838f261d14663fe88e10ce50c8e3ba800482fb23843fe400582fa00147d38323277244ea002c54726a644ec1918659000a11ac73e8e7b0a32433c035846925be17942a891390c621a2a28cc5190a8e0ddc8a192a10a320db499783228a3344ec88c86310a314ba603592de8a3344ec1918659000a11ac73e8e7b0a3244e40ba90cf00d611a42f285510d171a2c441c17b2151150e26885ac8a33220c8a183230a3201ac867816d2152147c9ad45198a8e077c02588832286194410e8851111e23bc002846b22760c8c32c86810dda39f473d846925be179429f90cf02da42a428c85ad09961324838913f05aa150a441c00508d644ec1918659227a433c44192a0a27b01ac2aa8468910744ec191925b00d64c822a3d10d064644ec0be827326a905f62a3817d215200cc191800508d6151c405c061010d05f6405913902fa449a423c5c50a4d202e89d83230a8e018496f93408a8f449c1918fa70a8e3e9c893913b26920c8a345c0410892148c26f454780d64cfa2a1c7b70db50c8e9938045225e10dc89d85431f4e017402f805b219e443483881df0ca60c8c32a8657227e450c16f853306ee4d2a191c5431f4e0c8c89d827d0a250c8e89793270a863e9c02f910d0ca601748678045086e44ec8939119048a0ba4428888f1142151c89c83230cae220a2a3d32700ba05dc8674323864644622a0c42d03a10c8e99385431f4e017c886805d219e449c8978653008a10dc12282e910a2223c450888322760c8c317936286474c9c2a18fa7008a44bc02e90cf00be443412282e9108e23fc4348851111e23bc02d907105aa194c00c800d002a0014235913b0d024d943768e7d1cf6187c34586d7227e1c5c349913d0ec210bc99985470a820c8c07b85ad054240740d580c88a874c9c022800d225e0014235913b1cfa39ec23a91390c62147422490a90b8a143497486410cb61954886913f03be446412382d702da086c867884b00c623dc838880b01f6037c049901d097a150a974d12f000a11d489c9327001a44ec318846b0a1a11242e2851d2152011473e8e7b0d0a1a0411d86ed273e09cc88c910d0ca605b4867806320e20b5407d9325108e23fc43483250a8612f425d92e920394e7e897800508ea44e428d91410f0a449a9a5d39f043d137e24f85ac89b7136c2ce84dea64f44bc002846b22764c9c9a5913908ea3e9c13e93b1806e022a403c8ff100d23a647b88e8a69744ec96b8fa72276001428e90a92762196c8869119048e05b48678641009a077c32a913f05ae086c42588f7101618c423593b3007a4074080934b036206f4838809301b94d2e002846b22323e9c89d86312762196c8868655227e1474854824702da433c9d980110c8201340ef82d70436214444788a126954ec689d80051f4e18c488c846b1cfa39ec99093b70202407401e93b0a76f44647d393212276001423586310d0a09cc88686530d021bb411d804d2766004401e901d276e41c416a809327324b9421681b103b215cc0b153b7802244343298437037a4b740b1836d0a524e7c99e53b39cfa39ec9d8c4490b8a143424f8542a7574a1419245438a864dac2d65327a24e4c9c3c89138a73f214444788a108ad4e660ef9398a6ef024406f534f837a058a993d3271f4e00142359346a69710dc0b1852908ad4d1e01b8086a683449c002846b269e433a441d1430a66115a046c90f11060f82002c08d000a01847d3806b26814cbe2a58764a60b19649a54005811a44ec8979305000a017c886805b20e2446416a804500ba433c32981df04fa10dc96b91390a5a) (q (ReplayFast.packedGroup 6 0x48a928d251225644241249114a70b01844875365a6f64d94236911b048a443a9bdd12508da44a29b7d0d108da4332251c4a3014539e673b8e790b594da6869846f21994d968859125048a445a9b1c03724e14d8607f80f920314d2683a877b20f914ae295907520de41a43889201a692449a295d20109fa22c446a92750a5644cc89391108a57488c88581bf0a55488e02882d50c92086a900d2230e22444432992e324024cf29adc88b09f94d6632f8468a6a744ac2379124a69b41d4237906ea5bf4d2c99b92dea697445c237911ca6934a2c27e5341a0e611e483a52e380a20b5410d92e301c14cf68939339a63a4502992c42f27314c861939285042d4c3616a80930ca649f2984c1bf20e6446c947910ea5eb014c947525da4ba449a972c63708914b7e388870b22914b262cd85a309b14a7638b8680a5230a0488c91e0a51f449c32982d524b949f606f92e3043547868f0913108de451293cd1270ca60b54122925d91424c9c10d5251a4a244741229110a4a3093412f9106a487198411a49058b22241291bc5eb0af1488e88b87112265480e2f092d0a40306c4855c36d02c9429e855846f214d479e47486d6a3c311e42369132a233199c234490f8cb211a2482c59509b12406328927c8fcb03dc3f248ff80a24b9239ec1dd0e7923f620291e691f300e499048f78c924462478c65d261923ae32592de91c3018c92148d780c64942469c7a323c1232602388e0918f012c99248c580b24dea460c43725e90ba602c82e8917f077492e40d38f3e034a457c63124f1068e0c681a28367063c0d941b9831e06e23d6c7970f5907e60ee81f883e707740f941f783ba07da0d2c18d0349069e0c681a6833f06340cf41a1831a068244cc3a7240106ee0c781ba836f063c0db41b5831e06d210fc1df043d085e0ef821688ab10dc22a421b83be086a10cc1df04311ee63cc87b888af10dc22b483b913220ea417c899105d206644c8818911f234c457482391a6208a3f5c88f0fd5201644788048fd323243f4489f9192227a406c8c9101902564788094915b23c445648a791e2229a42ac8f110a92056478881490eb23f443a485391fa214a442c90511091f8648287e0915724144554887921e221a08ac90f022921ee487887a916723ac47c488b91ee22ca400c9011001002e47f800a8c13235c304458f918e163a444c8c50b1d221e45f858e910b23042c743e191160f8240dc88707c11ffe44483e08fc322141f041159036045204ac7ff0129002e3f0800a8fd31fa400547eb8fd6002a8c6c05326d1450e02e939aa283016499e513f88ea4d8289ec1e3259144ee0f29290a25f1e848c641f58c5207d2893c05925391ece3cf87b28247066409147338f421cca14fc1e7053d08d60f2823484670794119420d83c60832105c1e30415081e0f182068413078c104423183ca08c234bc7a30d2d1ec63cf87b08f5f1e7c3d7433f83d20cfa102c1e30409071e0cb81c68f6b1e7c3da510d80d248da854c6632279230e03493388aa701b491143238b96480a0dfc05300b241a2002c005215244bc1918059221a06fc461805d0aa648dc9844553a15244bc1918059221a230c0df82710aa6449a89cc5030aad42a60df8005215244ec89c50cf8bfe1b5a854c8c3000a1e4c3bd8787224e450c8a085550cc60e4491f48c3837e433c461805f227e449c0b790a90ff644fc89390cf02ee44e40df848f251e015c897533f8dca1c6a89fd13f22724a3c0df913f2272230c13890cf00ae44bc247808ea27f06fc461827100be4ea486748c3a19e443446181bf00aa44fa999c09301bd4cb6372871ea64306a409d931580360322947c1bf227f0c8c002913b9cf64c2288cc249251d39ee247854b25dd0c8e002912f064639ec23991390a3645043c4876f2276449a73dc005265a44640028e7b26113e9e34786c69cf74ccc73d9127064600148978647037e4cac2a78391221a0924947913e9cf70c8c002912f0c8e0f041da93910aa700143c98fa722710c8e00290cf064642a40b8855290a306c40ec4323a23244bc002832308e6154e98a91388647433c0028323221a154c31285252281154e89780050492191c21b8553111e214499e814b26410c8e73d9127037e4cac19153378c6e4dba8fdc42723f520b641683e111a6222a11bc27100be0794948866105d60bc411b5333800a189428d9140a65b1e3489c532b80be09c473e5327911e21427d3c77d228619942a78fa6a5f3093497c4237a6f208da98ac51b26294c8e24f84c6a51f077c16b86f9251d4a369468672a643115444f88c911be1c3c33952f1806e1254978455f8c8e157a91bc1e5072e48da003c0070ce54c662d18560a62707941c7866504654c462f49259893e135a73ec1e51cf944fe92c913e904f209c21848c3918644e290dc43724354c3e332838f247d144628885aca61b15243b052c78a464b1a983c1df05be086a981c6f50ce508760ef821ca5f3077c3249392837f06fc88c4453886e0db4229933ca5bf077c9b482df264549669888004a49b191c980445390a2223c229501d81ea01fa7d3c3971f4d114e45084529f4f00143c4930c8aa72284002852b8c8e23d20dfcfa7037e14ac2948553225e00140ba90cf0aaa4962461c78d0009226e2ff86728aa7001423f8261086e191c02684551136) (ReplayFast.packedGroup 6 0x14ac27d90d501c21254029846b0c8e23d444e92e100be09c49cd932b037e407c049911f01be44cc166913aa03f407c3bd9022a267453c3bd9146a1ab13ec24a90d4a2630afc3488b54a25312a436341bf837e446a88fc053231a0b649d250d5a1aa4a2c8a250d58f1a48da868c44b09b514ae27d852b0ac649e2295c0e10a5609c402f90cd806e0212855c33b225d14ae27d928b225214aa83dd0cd11e941be2d085ab09b13ffe2f481c696ab026414f452b8a5644cc24c91308a57123c2489144837f1e4c3bd91152656448a070c4fb01c24354070852b20d6001485581051ffe450c82e906909f6122c8378653037e11ac296845511424c9c3c6907505d241b45aa830b043e0db41bb907d0cae48fc3c1907a96ab08741b681450ade0f3c5aa81cd17ed0ba612282e8a157038427d90d501c241a400284fb091641bc835846b0e2617cc90040e189f603848558495221d42ae27d92f9000a0384883846b092e444407f805321a1038627d849709f611ac97c8005224e2284993889d25c2194c029844b223e03fc16a80e1043e42ac0a293b8a23f13ec971911ea15742ac07052f989f6122c24b91330f1a49e2977c64904924daa971c78d223942ae0d890ab043d4a4632a862d0e2e1a0a947c0f90eea408a945c78d0f2244aa93cc495091644c291bd14522531e3c89451e18b7e17ea892c0e1028a087a885c5eb03a541de02e80848f1717043da476780aa4be2295c4fb08d608ec2958499092219e413e876722121e448874767a0ee41b4839906f0f161dfc83d907d0e4e47843b3507780a241dc898928f223541de83b92f50f22449283bc791222914ae27d823b08d614ac83a9111223a4bd424591328a5713ec93c800509f614ac11d846b009e122c83b9107221603fc388864711ea2274445923709f941de27d823b08d61e3488f9223109e227c89390768a5713ec29592798f1a435624a90728a57001427d848b047611ac9dc90d5220e442c07f852b246f12542b79308a1ab00143c68649047643541b6816503624a4488fc49522354356235933d20ef1254898400791ea1bdc003505591b2226e93a912689f700149b184fb1136017c83b905d2762017c88c906f00ae08ec13a827120ea41b483586470e22435446c927508aa14b4839816f0a3a415286ac6730c4a1e4c83d851b20e541de44d805f20ee09d432d82350d0e1a1431690d38dca1c7283bd077011d433694584f8a0ef00149b184fb113641dc13890d521994346323871111ea22742b7935aa19b44540bb90cc826704cc09150cda23a445488d851b0f12448283bc05f2762434c02f9119219a191c02988f5113a222c13890d1219203fc388923709f923ae2108434913741dc44d938520de41a49b1905d09f6023c11d827d11d541de44d84fb26c60014047823b04fa41dc93c911f220e435607f90d4a23f014c94793b7222941de13e93852739226e44d936320d213ec83a906b20ee001283cc21d263a115283bd05d0e2241e483782490c92447c893810524ea3ffc46c86730c464cdc83b507980c241e28f3c14b08a9447e86a905ca0f30924324805525de4d6483e907925b20b5c47b884b0bfe479a475d3b720d9226e047889b09f64d8c00293b9009e08ec97180ff223a445c883864711d64cf489388c5223e0db493a912311b2197491f9121264318943868672a5c743549dc51e186da4cf244dc06127620184234864126b213ec9b180050476226c030808700624d8486acaad0296051c5498a45218f17a421481c6a14f0b5410d489ba1a6431c86a805105be1bdc10d884b11aa23a446c889b0dad13ee047936309f6417400291e1214e147482a827d02de41b2853d34d20ea4bbc28d907d0ede41ea27dc4fb214e09d404750a789f6017c88c91e126c600149b48037011609c49a9851d214d13ee27d808ea5bf00dc865c6310891428e37284da89f74b7c9a091e126c6001411d827d2196428c27d80ff222a146c3c29120a14709f4884851d02de428a27dc00526c64d0411d92df04fa432c0279321224a445401b86310ca60b5497187130892086c9cc84a9109610b444584faa6434d0411d92df04fa478400293632196013c1b793210ca60ba4427889f08ae4d2c0a392e2a69714740b790a4a643445c16a8713085e4c82865d0cd2196431c86480530ca603fc16a871326494b7e0479341000a4ea49b193690476013c9a582d52776086c425888b10da03fc01b8087002a4ef4049937b25be4e64192842d0542033425492e309f706c40ec85eb09f54ef69dd80ff26d54eee324865322654ea6885846f2221429e0b790a6a6f74084237901aa6834784030935908d2182c9a0536b85aa49f29a0c0370892127c9b584dca52303fc97151e1800a4784948934120e64e14236906ea3c300dc02f9119011609d48f05291800a4a449b293af23c14dbe32b8684a6cb00dc4055291800a4d8c94893a901fe4d949b7804f26f64eec236910f0ca60ba4971884f113e051c22b53bb82ee44c2948c03700c2243c948808aa73b4494866910b06de445c07f82d515264e7453e527980a6432c86392792191434686890cb0f26434a9dcd0c700a2433486990c904924a3a9dbc36f26794ece04d80caa753446c2369116a73f09d49c9c05f01114e4632b936ca71b0794010538983ca19849ab80210672)))) (q (q (ReplayFast.packedGroup 6 0x14749749326a77f013c7fe847527514dee326802501ea4dea9dec17923354eee31581f6a773192c012810325454ec644d87f4a75b05e486253a982f2474428e90c4a74b06f4881539f809e3ff4238935523654e7632c848925d54e4e9b490c4a713193402580fd26f70b7c03f9349a52a086a83ad0752692475c0278ffd2322091c12e825322e2466c8a688c3007e4dde82e9102a6e719642468684a6d3013c7fe816d02f6440c97491d0a6c7013c7fe88c325d24d868cd935b82fe47429a9c16d22054d3696a91b2a51708ec0278ffd1eaa3d4c319820b2696440c945806923f54d2e0278ffd02e605b48cd835b21894d260278ffd04c246429a0c48908914c763338234a0eb013c7fe9075229a094c8c8530d809e3ff496ac4712391451e2f581daa0eb013c7fe9147233641d4945d171048e46428a3c04f1ffa09748c850758476013c7fe919104c2475c31988c30416440c1ad905d82da4312027c04f20ea41748a3823b232212648eb824922e2017c9cd5075a0ea451e027905d228e46cc030848f2729451e82e8031009e451c8cd928b0c8e194c8eb9171093209f49c9528b809e451c8cd928b25ae475a945d19125164b5402f805b22e2426c91188d511b24c3296ad05d0062021c24a804ea0bb4b5411d9147233609c48b8919120ba440c02a827d23ae192413b914d20a600b415388bf107a2354853909b04360b5c8ed924111b64a2c26991b3261b4724978c71108de19ca96ad1c920a6013c96a92f1006e125404552f1a3220414022806100be016c8d99171261a426a96ad191009e00dc24a808b00be45c411e8249229a475c31986870d0a195438e505da0a6013c97891472336464411d827704fa09c48a691d722e2189c1538649261220f4420924111aa21b446d92232136472438881050ce60c94237905ca28f013c8a3849925aa4c749b19102a63b04f48c891c9263a414c0829147074a09ec13a914d059645c41cf82a706de29aa98ec04f228e126401892712206147498e5327a63a440a96ac04f25aa451a98ec16f21894c2601682a724e54be62948456a51f01541b7821ca517013c93cc6250a36477290dc63d041544ee01a808aa24b18cc10448a1a482236c33947e58a064dca295c5c52645013e01b91d1009e14ac8d988a10fca475c02e9023892e021a3f2d14d006e408c31384730c8e1f948c8907704e245c48e490d58e222ab682a86729143013c8e880351142475c3c9919b04ee41da450c035009e09ec83b47e5a32208ec3f2914d006a41da3f2c255047a09448eb91711186466a295c037009e122c938417784760212044c1a903a5013e02791b300c205dc82980310916021a027d1030fca426c0bb905300624744225855d0a56013c8b8805f273e02248eb82712045013e02791910ca62ab44509327214e41d611d808e955b486c8e4452ba20614b484d804f232211ac29591d70c8e11544509327155a45c412490a6955b472429591d7220614b484d91910e2203fc561871b0dca44ec83a452b88d6440c296844b2136013c8c891c901fe114444e88a109b64b849938655155a45c413a805f0896136c11a93a7059a14aa556c04f23220b5432991248fcb05dc829803100b6021488191d124f21f948b8827104ea43523f2c46b155a1f948a6823b0ca641d444d827d11b2475c31386730e1a472293cc17720a6016c9ca521b8a5a11b422a505d85ae41748d947e584ee41d20bbd10323a21f9484d8177243548de01a8086a437016c91b514f806a0b2a0bbc177155b122c8d94177a3a2440c0bb8aad089614b42ae8a5d092e475c8c8825f04aa466c8a7914c955b464408291c882ef474411d846b22064644945917102ee466c13b827d229a475c01682a70c4e192445f924111b619cc47fc71123911f9688191d12322024c07b8aad08d61f940d8921b24f24e9c11d88ff22e24a2e138907491ff464447f86530c9246cc24891d6a4f3013c8c8806100be46cc8b8852d0ca60b549d68454a437486c88151fb8cb618cc9ab8235041647ec10447e5955a11ac8c880f72206474424591b30aba14b40bb8a49233605c409f90c524f21f948b8805f04e24e9a93cc033005a453413b835b248718fc105523f827e002a556d19101ee0354052910323a2490c91f91030ae22ab40a38a44a487474492192790ad62ab293cd1911ffe0f942158425058e15a45398aa1060a29fa921d10323a248fe2ae8061246f021c019921b82e24312900c63f0411453e930914b8f0e4772102c0350409451e3c791d6a2671e048ee50d5a046475a83ec78d23ad41d60bb919aa0e700d4042506d80b6021a82ec4d323b5408e3c9919aa0431924127821aa03f21f41be4dfb8ca6016416b925c85e70bcc33092348c9f0bcc92144fb844203c40b2423788520e720dfc057243503860df80e10c9e13ec26d8dfb1bf208da27dc1bf203e417427d907302ee41b227dc49509f5407e0df80e109f6407c886907d092a41cc81088c30efe41b2810c1bf01c2407c27d849520e644349a4501f837e038413a827120ea1e3c836464f891613ea0dfc1bf092e13ea295c05308a2227496492e126ee4e220dfc0e100be13ec23580050a56112c02990d504e24cac9cd81bf2296408432780f9012623d444e92e101be0b3489d84da837f4354070805f04e24e6c9958005251e) (ReplayFast.packedGroup 6 0x6c8e480d10e2210f45f6518d8a7e013c7fe909b008e464407d81ad2206149447f803f248523fe8ee8625009e3ff4130834124f21fdc920918d03ee23fa8c6c04f231a3ff293cc04f1ffa01fc8c6c02911ff4d2c8a6460d807e18f41b0820a835b06b48d9853f0122013c7fe909b232203ec47f878d23a20c9e2438ab0835b013c7fe919104c2426c07d81ad231a47420d6c04f1ffa11dc323909b008e464407d93010359024684d919101221834193518d809e3ff43238477009e3ff428e9329218906b611d804f1ffa01fc014817f035a4532437c627261118363358720864f08ec0278ffd01f6011c8eb826f04e645348cd8029264e1fdc920834723ba013c7fe852527590246376909b23220004330860d23ae472498180912336230c881804f1ffa03ec023800d00da46cc193825308a34a2c8a64327809e3ff423893bb00fe1fd43fc92751116114427e85290a5a17ac8e884930af102460278ffd01f6011c2178091009e3ff412e80010cc23d547a98235059a0c9c43792f3264e008c014918c8c1b0004330860d24f24c0e3728234a4f3013c7fe809180d20242306c04f1ffa098437680fb000219840238f551ea6466c3068233276a4d5c17882eb2366005c00691db229a0fdc1aa833f0c1e082a306d19b009e3ff413086ed01f60004372860ca3b7191c23b91da8c1b0e0c1c380010cc2013c7fe8047046a0054006806d236611dc323860d229a476e01486270a3118367aa8f530c1a476c9c19052a3b7191c0278ffd08ee0094951460d8412183414f83f68deb1a5414f454582ea4742048c1732205000604891d723b641d42a286f5229a189c32193032726440c0278ffd11be4bcc00048a18c4e190c37c88a126114076012804720391bd68ed809123ae1bd49df91d1274a4bcc46f854523b602448eb864320ea49e433953bfa74a1fd446a91db20ea013c7fe93bf22e2012c1779190a77f02448eb91db277e4e9497988df0a8a476c04891d70c8641d433986210c4a1e4c02191dd23360d74135820aa77f1bdc8e453a5a726440c0278ffd00030004022804b008e01348b8909b23661ff48e881bd009e3ff40bd817f218a466c1c69230800315140278ffd0002414c012907527494e4e2a2804f1ffa0004829802520ea01249c993a580fe04048c85393809e3ff402485450002414c8ed809123ae41d48e4907b0c4a47749c9919b0f26146c8e85393a726453404891d70002414c8e48043009e3ff48ed90750a8a012483d862523ba18843fa88d506ba082c135919105de45c29c9c09123ae476c83a85450c4e013c7fe800120a601248e4907b804a190c08186f70a33146403f45458122475c29fc04f02363ff227dc5450a7e16b2000c09123ae013c7fe8001023711f48e440018122475c08d914d0c4e476c321907509f6000497988df260513ee0278ffd008a0124025804700e6440c8b8909b20f646cc04891d720ea476c0de92af23221c6c37c8a611562116427d400180024d8683a804f1ffa01fc36cc6d9232113460278ffd02da4e9208dd07b2366046c862919123b602448eb91c90dee013c7fe81070e362ac40bd848723a106b6135919a8237013c7fe803b20f646cc0f184d12136019c04b8021022e440c024800120ea4d8403f87f91116046c83d91b30122475c8ed8f551ea6150c8e481ad0dee13e425492a8a6c34e4c8e444d1807600048c8804f1ffa011c8ed809123ae190c83a86f905b203ec03f87f925e621b446f83250ce60a84312913d06c24772001c2df2041000683d91b3009e3ff47aa8f530002000c0148027229a43148e4939309a2426c8ed809123ae472437b864320ea013c7fe91910e364dac5308ab122e2121c135936089a3132c26892c6a727013c36d8ffca7070aec1fb53638352045c868c35b027541ee01e907b21a1452e292914b23a141ee04b804f1ffa01348ed809123ae190c9b18027218a4e0c25491c923221bdc083907aa6c747240278ffd23b602448eb864320ea4a8c36dc1072321001e32180068123013c7fe919101221b6608391c88123013c7fe86d923664b548ed86d92366464483a80911bf645c2048d1db0db246cc325804f1ffa024483a8f551ea6019436d914d00524a8a36dc0430db5222645688888db3013c7fe86d90092012c881936322e11b669c980912392019c0278ffd1eaa3d4c9cf86d9005200948a69053091249144878523097a1f929cfc04f1ffa11ec8fdc51d23a11b668c891db23921bfc83a804f1ffa01fc3fc888b00821b6427c518da29a1b6e13791fa8db312a431893408a87132c2a142ef8c9a0bba048d19120ea476c0278ffd2136011c16c80fb0db2466c9dd93bf11aa49d440386db22e2196c13980df0122024c829918d236601b49da8235070e0bf414a93c1035200e406884a923921bfc9cf807f09f2222c3fc53c1a1361b648cd804f1ffa476c8c893bf11aa1b6c8b888c326ed4efe36c919b2776013c7fe919101f6011c83a87f500fe013c7fe930d23664da4862851d23a211ec8e453bb809e3ff40118029004e4534862935b84f218cc998c35b04151b660278ffd0db2009c862851d26b54636986918c8db719344634347868e4eea36cd19123b641d416c804f1ffa03ec02393270ff221b437e93308c031b6430086daa64f013c7fe807f277e46cc8e4847b23a2)) (q (ReplayFast.packedGroup 6 0xbfa9eac29b05f94f4e35986a90c3d4f463a087470c3d4f3e18993cd80f204429e5c5d30baa34829e4c5b5278914462e7879f0d72127c28887b487af14940d742b9818606ba159c2b907ae0aca9e3c0d509c14c662f2931909c14f1620280b103494f0e11082faa78313ec26c53bf8b9e48729dbc3fb060a4eda889cfab2292093c88942ff8c7a083217dc2ff07ca0bea9dec06708d14eee18193b785160ad29dac69924394eb63e287d11a914ea633282328247142c09153a580ca08c29cfd3b509b54e5e854911907354e4e1ff81ed07760d4a9c2c4a701454e0e31c82088a9318542a453778516046a8f5c22304560f32327c72f0c9d06ee3dc91eb03754da6046885705614d6e9ad82e4840f18e4103536390fe206a9b0c7e110fa0de29adc83910cd24269868909034d4d4e1ef834ca69b217c8f481a6a697081c994c63d0c721ed2993c28b06120ad2986c6a10b6e1eb2980c85910e64c02981c3df05460d32980c2b507be0d3a96ac7e90c114a2e35b92898d56187a93cc22f05f149ae0fd8362a3f7167426351f1844e0e628eec5c10f61475e1be91d190fe20d28e4c5c1213546ce31d8448a3371984119519180ca0bf28c6c3390a0e048a8b8c24122ad4536161914b8c72082a899c1fb06c9440e2818558a1bb118c30f50c580ca0082853c2cf06f5426e35d921ca0fb487434c84b4a0f304b40d1507586d20fac162505d87ca0b12829c50f0b593ff60a5837c9f630cb40464f91896222b44154f558c7a081a47fc817103d231e31b883f85860a6436346db84420bda29fc3c70d0d13563198206868f02d406c8307037249ac0e2c815106d047e08f81c500b2015c7c841c5823e3ec402a8f96823f0124025804d21b902462489384809f018c8f84001812200040278ffd1eaa3d4c26a84cd023e009c96390c4823f047c000809109a646cc0278ffd239211c40e290750db5047e000809109a646cc0278ffd239211c40e2853f023e41d43fb87f5248249d489388f522e217f41378273229a466c014834703ee47741a2852521891b6e36d807e8fff018c08b924a8db3194c10d4695a612040441f41c58002024402781c51ff914fe0488001009e3ff429f81c5809a071229fc091000214fc0e2464f82320cfa29fc04f1ffa14fc01390c523ae14748a5453f809e3ff48eb84770c8e4c049b044d180ca0bca229c62700521fdc3fa924111aa22fc0fb902107fe0a2c22944cf8052040441f886e88a71924025902108a6087208fc0910002134c08f4453865a105417288650ffd0bd632486270e2219ca08fc04f1ffa1b648d9811f229a0004048845122e2194c17a804f1ffa00a4025907525110bd6048800109a64c348d9411f812200040278ffd023e134c9a6411f8002024408f81c589a646ca08fc4cf01223d547a9845323ae18cc29f811f05ea440c26883550086082495283f7038a0e240b044d188a6475c319804304150bd60278ffd09a2417208fc53f009e3ff426890c508a6475c31980010caa024426781e31eaa3d4c008820b06aa0d749a9801b023e1ccc30f869507ee0bd40e280f28a7f013c7fe84d1277a4312291c1bd02d5134622991d70002133c048845122e200fc9ad8523022e194c0278ffd009641d404881bd269e48c4294836d20f1114e000809108a245c4329804f1ffa012c83a84532696440c268914104360db416688e089a300040488451272e45c2229c0910c9e14fc86284d122060004048845122e2194c0278ffd009641d431f820b08a64b72327c04f0c9e3ff2267c04f1ffa02440319103099e475c327c16d218a14fe30691328a470004048845122e2440c83a93b72335133e048806322060034319934b04151146032864e8237023442b82b48123046c020809108a247ea048c11b012245c40278ffd0482092c127914d23364d6c8eb44518236426c0278ffd239203f49cf84cf08a2414c08d8041009e3ff484d804700fe05d40bf80292206466c9b1914c899f41f43fa927508a2414c08d8041012245c40008f551ea618c48e4939f224e46cc9a084bd099e4b1a228c11b08a2475c29291dd0a461e1c8e845238a3a046a228d09b009e3ff407a80250236010404891710a3a474429191b30ca611d4951824108a1148e318811b00824d0424f811b0c6201042919341014a131a08dc04f1ffa431408d93bc898700f4261844887270d140f9411ba18a0e4c8eb9191012245c40278ffd049e009c84d804701f6488c42792f3023601fa1c9c04f1ffa009c04891712136011c1c9914d04824da48d98653232203ec853884f25e64b5403f44ff8be613fa1c9d19104f218cc0008655009e3ff4013809122e2426c023824701f64da48d98653118e1a14427846b25e601fa048c04f1ffa02448eb83932336230c881905d0122475c1c9919b118614fa2a2c03f26b514fe881804f1ffa14742a24393809e3ff40bf93a885e30fdc0d6c72b067d02460d6804f1ffa00043308091218a0bc417593bc85e3013c7fe809126ed0bae034838d26ad02460d680010cc23d547a9809100d208d49ab82f105d60e4c1fb40918a7e06b40278ffd2136464407d80472206149447f8091004600a4921914c8123013c7fe909b008e464407d8091035a14fc881852511fe098403f87f7248246348a6804110de22fc82982a1009e3ff413081a90276) (q (ReplayFast.packedGroup 6 0x5ec798816d1cc21a3479e88bf107a23540cc819702f24b740b18eed06da15341c68f0722823a9a346c02302da39849748f07009a01fc2388f1e8c53094c3fb924124e618ac7a7851b02f63cc22a0c09301ee02e2004c3f1058e3d2c00492b3055616ac2cc8037098e3664256810514e1036e3178680801306640cd924b0012376c083870b1e96008c0ca819727ca370c314825301b6210443685410651036e9f292731b85002600481010556036c7a583f1058e16ac2cc84c70d1a3c9c2568f1b1df6010c130800503ba21bc41e84d31c16011c4694f278b561664263810105560fc41638a7091c711f42698f028d1b16ac2cc84c7001204041558f4b07e20b1c34688e30e162d863908c4291c701340cc819b1e361c1413091db24960012346c04d020212b478d80430e0a09848ed800480130aac06d8f4b00460fc416385ab032a16641f6868d03d607743148253261220f447184c7001210dc026869508e23c9c02083691c660d245768c17015a049c00540098b56166426382530c524c244208803107a077408082ab00460fc4163800911a7008c0ca8a711452247c25680ad0082002c0938e328013002402380b9095a234a471c2530c524c24420886d1006238c08082ab00462d8405c80090d2a11ac317865502020aac34086ed0d4e1f4c1944b61808212b428d8e3315f305ec78b48d39c16134c77d468d82020aaca0083f1058e16ac2cc84c7000a12b453840db9e960fc41f380db05f22be4469825300861a32469caf904760fc41f380db05f216642d085ab0b4e234c7a5801307da4fc4605825504a2368c6c7865b0c6239f430f8733273a135a57cc0db059a3d2c57c8b61006e35dc0828d9896c32d8494292b3806e35da942c6f305560c94435924103ea302e02180371b052be61f883e701b60be41668f4b004650049f2868d0c5249cc420886d133a1c24192499d820e04046ed47e3871a4b72351ce2f02f23b72346c0410a3338841a2c199032e05e40b68e751c8e0e340b040db9e960fc4163940127ca036c37993f1068a1a346c181010d4614649428e6c8a3350049f8868d0d460d146c1810107e20b1c7a580db0de64f9401187e30a3248d44ce827315f239d25e1c86d085e0ca257cc179131926766c18287071a391c0b6898d8082388228cc6410cce196c73b8e81009a188c23b85188fc74e345e146a39b0608ec9fb8261046a196c740468da7e25004346823b27ee094c12a82350cb6368a346c629068a4fc41f882c71e96500406d86f30d1a4f940fa884111c61a8c2568d99068a0fc41638f4b2802036c34693e50de618a40fa884111c61a8c256886d108a040419282d71d3607749f28f4b00460fc416385ab032a16840208e3309ae199c11a87e315f202b44c6846b0912228478d498d933a065457c8c39024e01d43f447e39c661c6c13981791dc10d169f883f1058e3d2ca0080db0de64f942cc85a10b56169c46980231b8635dc314825324e620f446a92b3068a371c02582ee868b1a343798dc30c52008c12992732482236c41e94031bc2196c13983448da705fc6ee43459ba6370c0ee801307da01043188dbd06c6187c1a28723131a302c3f186d3183d500e321867308ee11fc6eb8ddd00821ff49ffcdbd27e705b46e052b387e20b1c9598bc3271a371a9f8c0371e95303616c80f70649036e9f28e8901b62d8601b8daa81b737a4011825303ea210440180db008238fa06dcde9020237a42d58599098e3c8c25685ab033216842cc85a7032e30345b080b901b6385c0bd816d1e6a398c26b854d269d4fae32d8234a71b08d432d871aa5670b5c1238bbaa50b0b5c326804b064a4a1410d4f4b8332066c92592b307e20b1c0cc83e703364fac9f88f4b271a0be27a5d3e50336065c9f393f327fe3d2c16c80f31c294ffe9f393f90332066c2568f2305ae4e3474d53f3a7ce06640cd8de905ae4e346e353e5a7e64f946f253f3854e0aac74253efa7de0b6416a8eaaa7df16ac2d085990b4e37f416b8e16a7d70fc416385ab0b323b349f58dcca5670fc416385ab0b324acc7668dcd28024fae2638e71055a4fe42568ec0a56706640cd924b07ce0fc416393eb25660bdc9f9819903364ffc9f78020a7ff371c6dc8dc305aa0aa49f353efa7e60aac1f882c727e64acc9f593ff12f218442d585a127de13629ffd3eb0b561664a0184c727fd4fee0cc819b27f5500e11d9402a5674fcc1f882c727d616ac2cc84c7256608ec9ff94039b8e08f41248dc3224a37829ffc19903360aac9fc84ad24963a6c11e8004a567134c0cc819b27fe0aac9fc84ad24963a6c77d8021000a194c02c861103ea112441e846b25654ffe0cc819b032e376c38594011b860aa401093ff133550060cc819b24954ffe37280f2a7fb4a5403f53fb83c600829fcc1990336265c01053f7a7ee08f41298d86a7ef39b41238d82a7eb4fd412a82491cd94fd6740823d1d454fce1f882c70332066c0108de503c63a141538195127a4fc44cb80b312394fc62d58599098d4fbe2d5859927da131c22453ed8916122414153eb8332066c9c653e98c8e4a8a9f3c1990336262401053e58552370a9f1c1470369034e2e380d2a7c302dc0d250a388b203c4851489590fe2252349c7a30d2616b29efc5b520f14f760aa815b00414f6e2818560a7b308a414153d786c2) (ReplayFast.packedGroup 6 0x22179cf350a3a4ba417941f380960fc40cd819924960b0c012816b133a06541f381970d9e0b5c32682ef05f22124425924110da07cc23d86ff27320c9421682a703aa15cc73f41f3833606649258195000a0a9c0f98aeb27ce04b40208e328dab05ac4ce8ee90cb200241f881990336492c24482c31e5a1b5402580491d5639b472482a721523ac43db8c3c8dab066c0cc924b004a18b403f87f50ff2239c436888b132a3a6c7558e6d0dfe0a9c34a84fd065217fc2fe87cd0da92656012807f0ff2222c3fa88d50fee49040cd8199249606540ef82ef1d120a9c0f9899513262bcc01080411c7e1a0409586ed0fce02b427c8f229e5b1c5c9824ee9847205ac1f88199033637846d18ea30202091c92582c31d020a0c1538a529c1f05ec7964e078332065401f90d093330974774491f9b8e3aac74b8f4f1bf9236e129825d1ce922861398682900718b436586130d01036e2cc80da8d1b00a40128dc28c8b00fc9eb4643809a4a1c89f42398012190c347823908d605ac1f8819907da169c0cd863724960b0c3228d771b063664153802d04aa21bc2378479020a21046c98d9f1006197c26993591af6152c2a0891d0952187c366873f0e6519161f8819b033208e492582c30c8611ac0b5819708fe098423e8477133a3c5c6ed92f7000a3bec0ee82a710de134c9ac883d1c16153448f8a3f0126011c91f8e588c8706640cd924b047211ac0b586431aee36ac6c18d990df20a9c12a886f08de11e408288411b26367c436832505ae361c88c854b0eea36ca321c199033611fc130847d08ee267478b8ddb1e46001477d86f9054e21bc420886d064a0b5c74d81e50ffa008472c8041064f05b471942f39c7e05b4731423982d6236c130878d133a08e46ee8ddb0e22190a11cc19b0332492c0b588db133a1e3434682f304724a144cc423982d60014388878d1cfe236c4ce868d05e60c9c0b588db04c21e344ce8645004a08e4a0093e905e7098433585ab0b4216642d38e79099e2284025804700923c2c74b8e071caa1144179838d050d08e646d816b0f1a19140cc819b047226649258e7e9333098426788a1008e3cd42698e0e847305ac46d866b0e3e06640cd865f24961dd44cc854b04714a1613084cf1142011c02489411cc6134c6fa4645933a1bb41308ddd0c874a149878dc30c4e00a495992f311be19cc3218645090e37a44cc854b26b14ace03f804925654c3e13092850332066c0f18021007e36f40b692b392823702942c1990336492c8ed468d804a1a328edcdc31bae01348ed511f8b56168426b48f780b223da7a7c09301ee447a538c25510dd236e3c68d9f1aee05ac00483f10332066c92582c31b060a9c313825510de22849208dab11b61a3c53886ed0ce6191432386490f021e3c6d98d931b0e36bc6c7854b261d29c631b819903361b2c6cc87111872266c4fac441004126661308df11d16133c450804d008e3d6478984d31c3918a63888d988a271a3c94b416b8a263b240b586290f263ada3f1c43503a118a60b585131d9206640cb862902c20e443bd8ed88c5339342898ec902d605c471385250f0e3b520b5c5131d9218a40b587e3006e362a3f1c25b04c6093c7388eb71d1e00fc71381970fc629c20b5c5131d9218a40b580371b1611f476049418332065c2a6816282d718a401b85131d9218a44cc80231d8a37346c5816b1282253403f49998c4e010c73849418fee49040118043128239c21cbc201058505ae0cc8197009a012c0248ebd1d1e39342a6816b072e0e3476c877d1d6d25360818ec08c5318a4762493b8476098c12d8eb7266239c2314c5131d9237340cc819b1d8200840f181e51ce23a3c01686270c92090c314893b0ce6236c920894183ee147428d8e2706923b5249dc47d08de362c75e851b1cf63b543b78ed88c53144c764870d1d81144e0cc819b0c52144c01040db81b61ec2289c5131d8a0fc40f182c31b9a078c738819507da1474713851b1daa0da41a48941131602c449145139b9a078c738802d03ca18a47a780090a2608ec49d846b1d824fb424b8ebd1b16013494281030fea01fa49dc1e307e20b0c3168dcd0d023b042b181950b4216642fd85f3129a266450b80b70f7627d435c8a108a27158c49d8d8b0c523d3c289528583ca3a3c02c865303c639c40cc819711aa49d40df931708aa393476c852902d60e441b68eb7047e450249dcdcd03c639c401681e51d1e0fc416181950482012c4bc893b250a02c4235807f0fea49d424491271d793d3e0cc819b26353c9e2d585a10caa196426b4629804600243168dcd008600dc0208e711b16389c7a7862909264acc76081031e4e3a3c34282731d6e146c3c28ed4a71b18b494e4f279e4e3af4329847125454ace7138d8b032e190432d86591d1e3af4025816d1c9a4acc29492dd06da4504427889f08ad4ace0cc819702c54a1676285a10b3217ec76085f308f62faa7a7c23b04ae090475b8e8f1186196c7268f4b02e23b127a5c4930d0900267a580090c52010c0208dcd1d9a39c41568e2707e20b1c2d5859907da131c76084ad0a363b541b48349182d3c9e9748a7182da3932314c0411c4e00dc6c5817b1d8900267a580090c51234e5378af3016630ca45fc5a109b11a3613093e88c5337940118043006e01049f28e851b4e38ec12981010c52))))) (q (q (q (ReplayFast.packedGroup 6 0x16c4a68d8a8093012405581e5054902ae1f883e70336065c05580db05f203ca06dc0ab01b60fc418a82c3047205ac0cd81970a3203cc6eb80df0dca041453b82f50e223c0a06fc5ab0b4216642d38dd7054e39e2055c3f1062a0b0c11c804902d61fac05580df054e041448e82a4901b384416a8ea281bf39b416a8df8815708e40b587eb020a0f9c1f882f701b60c5416180090b5606542d0886b131224fc15380ab1cee39b46fc805109ba037c406884f1e5a39b49fa92231d0121ae02482a58332066c15247eb809206640cd82a504720f9c1f882f702d6371c6dc80ff05aa248206dc5ab0b42112c26c844b07e20c541618239009205ac00480db223e0bd43f54869955628bc05b8a6e8fd704140cc819b006e00843f582a712391fae082819b032e3a0438880f30dca24ba17ac009009218b47938717092e1a0206dc44b0b5616846e38dc305ea378424b80db09ad0bd611e846f20aa0bd236ac6e505f11a8e2d5844b117d0c5602481990336078c01a802084730c5477d8ddb02d6146470580f7047114661f883e70336065c079834589a60be218ace9b1bb605ac2d585a10336065c22580590ca60c5407b8e0b01e6135c37486e5059a5004002823d043621244279241113e21bc98491271e3618842358680862b06640cd924b1bb601240b583f10332066c1618005054e2474152c037004108e674d8ddb009205ac1f8819907ce066c17b8e0b05aa24840108035058600141538a6683e7112c88f4049809236640f98efb009a0c540b5899d1bb608e428c85ab0b42135c26c86a307263a6c228834504760a9400246a383e605ac11c851900120fc40cc819b08d6036c92582c28727091c99d43158332066c925868c80930124254816b047207cc28c80090b560fc40cc85a10336492c1618392809306640cd8049062a492c6c1434584de114218ac04903e616ac2d084d707e207ac1618d7702d60a9c004823903e61464316819903361c5c32a930b0d02110436a802081b718b406d4049801205ac11c81f30a3218b41f8819903360124235847124960b0c18a8f0b01b71a3c38b865501b61b2218ac5ab0b421b3c26b404982d6267411c81f30a3206640cd80491bae0c541298344862b06640cd8315068b492c6e14315809a0024316816b07e207ac01482c300fe1fd43fc927511161ff46f4871726161a8c8938dc6809301240b5831504a60fc40f582c3068a1fac9fc844318651fae1f881eb058605ac11c81f30a3206640cd84470042264c33f86d58e26266a1a2c199033625e45df89f517790c560b5823903e6146400485ab07e206642d085990b4e066ca0082c31cf20c549fb81e5068a26340104315809a00944ce862d277201fc74487f50e2e4c2c93a87ea809305ac11c81f30a320a9c02487f524ea0c54a0086d48ffb1bfc27c46d58b5616842cc85a71cf239d402686d504e6230c73e8e4711823a2a18ac0490fea49d40b582a70542002411c81f30a3218b412e831527725004744871726161fae35186d5a24e39b2351c6550332066c0f2802108821a021c9d30b09ad0c5615381990336492c73b404982d60a9c11c81f30a320c54026804b00923a5c73b8e5527f6230c01f86a2862b05ac1538025133a08e40f9851900fe091c12e83151d2e39dc76e88c30a8a39540b68e2e862b05ac18a825d048e0a9c4ce823903e614640048199033613e4458927511ea192c9258e6d1d120e4c73a46d39d123bc42a28e3e8a3337846d18f1b1e0626740268471004a06640cd924b1d02094c152d35d0d2907ce11c81f3054a368c0cd819903ca00840208e3702da39743fe8e0e854b002479682a4872709cc94841d587ce10d42cc85a10bf606540cb81d485e71b4c6e942a5801218b40cd819903e60794010816b0b560fc42d083ed2496122402082c3223213741c9899d05e60a9436a83630fd621a4153851890d306545798c15025a38d40bf8e2a8fd736f40bc8dd28dab16842d3827320e24dbc2ad42a5833606640f28021008212249258667054a09cc7a542a5832e03540c5819507da0d8c36a8a45145e29bc5438ab5152610041968799083e17740dc88330fc20a8c1528dc285e705ac00481f307e2066c0cc924b05860e4c4ce81e5004201041798ddb1b7a11ec6ee92e927e50bce0cd819903ca008402082f31c662be4974816d1cb10bce0cd819903ca0084020847b05e6154c98e82730daa38d40bc8ee48dab0f9c1f6925b25d20e72179c2f3059a066c0cc81e50042010492580230cce065437f86d5054e39fc710925b25d23a2c723804902261edc49b8601147624cc47780ab0fd51b563168a7b0daa294c1298f4b1cfd1b561f38273086a1f1c5364393833606640f280210082008c6bb8d991b56302c08286ff054e4d546be823b04e6363c1c98bc3108107ce0b58199033607cc6bb8d991b0e041436a89951b560b5c32686ff2496360c01682a7064a21ac434924111ce433c93946d582d606640cd924b27ed07ce0048ee90c5a05ac0f9823b048e09749fb8e930a8a4dcc711817b1d3d07ce36a81f31b8e012c0b5899d0332066c92589950d1a37a4575c07f252a0bba36ac1f31bb63ba423d8ddd0a3a4ba49ff41f39dd21b540f98e9b08f63a7c28e92e91c4605b472441f38daa11ac7748659132a11a40f98f2308f60bca4cacee91e5a) (ReplayFast.packedGroup 6 0x53c753806300ba38546d3824725e9062e0358e6100ce38540308da7008a05340a78ea707e20f9c0c58ecd05ee0b541238bc9090e05d4798418b9c2a03f4730814d029e3a9c0048de5007608ec0c58f3d02e63bb476682d511921c44425884f10da4bcc192807f0542009c89e835b1c75062e7308e151d4e0fc41f383ed091209e476682f71dda0e6416a836f18c105360c58da708f624fc7988e610a3a05320c5d4010012379401d83ed00c23c1c237846d1e7a3cc413d86330a3a146c10592d706cd053e2d585a1280201944c6414d82da38ea004c0a5042e38544a6899311de369c0a6818b11de369c08182171c2a02942298f3d00120094025807f0fea49d446a87f703be16ac2cc80a5098e06540cb806700c63c1c73082a5086e194c8a0845504f205440a78b5315aa02b43f3445391de369c0818025009601fc3fa927511aa062c10b8e150332066c324821d2496019c0318f0723ce39820c5c8ef1b4e009408182171ae6062c74288071e7a11f412d8627132a3a9c025907b00fe133c2294995842e385405280650011201e10b8e15014a201c4c9cea700ca0122403ce85129a23bc6d38241100d25364778da7014a2532403c8ef1b4e012c3188025020616ac2cc80a5098e01fc3fa92751326201c22449938912449c78348ef842e385405288ee842f085c6d380d50b5602942d084d900c2002210bc0d50b5602942d082170092263603684d8842f3a9c0a680a5042e25362d58599098e11c423e8f071e7a18c49a08807801a002210bc09301f2011c75382171cc2009480e87f501ba0b5476642179d4e011c10b893f203a1fd493a91271e0e253446a821d06da201a4a6c6490ca23cf47a98489215124fe238847d08f63c1c79e92e91e61201e3fa92750332065c8938f0700d60582301c2df0c9a49f210bcea7029b091c76640dd83be201c46a821b042e0374301814d001524ce2ee81b891df016c00448e388e2238a473c623049e19ca45fc8b115461f1c56648b18f8a1f74554486f80da4c72435c1951083065c0e846fd8dfa3a3c1308ea28dfb091c1278ec885eb01242d585a105ea14b603084d8865316ac2d084dc85eb1bb40558195144e036c024800d07e20f9c38b831514c61acc35d86b914a6082452d80b71b9a0bd46dc806d05ee371c16a8a54862b1eec53242f5a3b63782174c47127710a9673081731dd9036e0558049001a0fc46c582a51af6019c03280631b26361c6bf82f501b60b1c18a852d0dfa09e46c782e90652212a37ec049001a362c1528d7b00ca0bd41f880db058e0c540558da71aee360c0fa8841065321b41948d771b4e0aac2d585991b32131c38584ad18850ca66bb8da7055616ac2cc86ed06523664263921d095a1f4c622452d809200346c582a51af6019417a83f101b60b1c18a8da71aee0aac0338d931b0e018c6bf819716a244946c181f5107a23540a29140862b08ec89293f681b7362c06d83150dfa36aa18ac2f5062a08ec94843158d1e0bd432a80db0dda18b402482a51af6018c6bf80651b0e019c6c9801907e2166418a929104f20b0c364868108d623149318db2862b018c6bf80651b0e019c6c98d8f06de4cf423587ea81b70bd402482a51af6019c6c980651b0e194c0318d7f1aee362c0558045001a16841f383ed0b4e21bc43582a701b6360c13c8d8f07320dbc4588717062a367c2ac852d19e522c66c38d8b1b560b5c992486f8b56168411d929109ad21ae17a8049054a35ec0318d7f00ca361c0338d931b1602ac02285a10b4e21246d58717062a367c2ac852d15850c5617a87eb08d60c52424c2d727560bba3f5c62d0c53195494e431585ea01241528d7b00c635fc0328d8700ce364c6c588c51bf636cc6d586570e2e22ba17ac049054a35ec0338d9300ca361c32980631afe35dc6c580ab0032368c12482f505ae36ac6cc846f118a36cc32e83150d1e4bfc6d7862521a90c566d18d991b161c446bb85ab07e216641638da7098e0aac2568b6085eb35ec0328d8b1b460c541428d7b062a01946c38249008a019c6c986530436212c43682f51b4e21249208a711b0618e40068195032e18a4351c2a1271e0832314cd7b00ca361c124804500ce364c329821b109621b43878324862b01946c38249008a019c6c986530436212c43682f51b4e003406d862906490a966bb8d8b015601240228093054a364c0368d87062a4bbc6d143159b1601241528d9300da01ac1f380d507e20bdc6c382d5062a21bc6bf8d77001a1fac06d862d0d4621ac161486f9afe361c1f383ed1b1e0e64122836f178d21ae9b985451b3e05c46be46a3a24a1a8a3f5c3151b1601241528d9300da361c16a83e701aa0fc417b8d77001a0b1c6d3912505561a8e9fb8bba862b362c02482a51b2601b46c382d507ce03541f882f71aee02ac18a82c71b4e0aac5334315862a03542d585a10d461c5c26e46a3854a364c024845d062a18b41528d930cb21a0218ac23b00920a946c98d8b00da361c6bb8093015601146d1864926d50bd6155870506490a9606a86a281b70a8406d416b832a065c0e940db854e4e0c6c140ab81b602ac0b5899d1aed08e60cc8195004e1a348688dbc82d7036c05581050202366206fc65308ad036e055804900b6036c6dc81051c15036e07b80ff1bb502ae0248dcd0156380407c8ec08157)) (q (ReplayFast.packedGroup 6 0x3b4440680490fc61bf2406c00909ee4cda400c00909ee3b041528ebd05be05dc9dc93371b991f8e32b938c805300940148dcc89ef075424984f68dfb3b6437e80fd1c0201940318e8f118a393237ed3351db113de7608009054a3af416f804d03aa18b40bb85991d8a08e402480ab1b9a006401293b900fe190c76887f91db21a3c38b86551116498c2f986c7095213da351c0ef09b10b7e2388ec0854b1a8c23586fd00ce3804270814d1d1e012c0ea817700121fac76882a505be212c970937501564ccc6e646a38dfa019c70084e1029a3a3c02581d502ee00243518ec5091a1fac768937b1b9a00a49c48ec08d471bf403586a28dfb0754004937500911a8e0ba8e4c89c3003401e8048899f194c92e44618d1e1c5c3754327825a067a184c1e30076008217ac4c5254d075611c81d4805306540cd802884730024068c195033600f426280ca8053008c0148e71098a0b0406841d582ee01240ea82f500ca08e418483271b8e3a5c75593b91d350c9e0bb804905ea019411c81d506120c9c2308025004e37346eb8de91b7a23dc31285251bd911863248049008a02ac0bb807f0fea2354810846105ae4a8c75e4461809201140bb8649015601fc3fa88d5043a0db493a80631e16398c462845526fe3d62193c049008a02ac7648de11d463d040128aea8473012417a806503aa02ac19382391d923c0c6f08ea308bb00941c9423983aa0bd4193804900c6011405581770472213c979889f00fe00940138dd71b8236f428e8647037e377211cc17703aa0bd411c832700121a3c024806300ca011400c80ab0b32118432392a311ea009444e86371b9a376c22e888b0e221974931912909f111860bb81d505ea0c9c004868f0092018c0328045003202ac2d585a10b32169c75e8dd71d2e395426792d91cf23c4c31c865d08c2187a193c8e31e3611dc77d423980121a3c02482f500c601940ea804501560c9c11c80490032002431b861e864f1bb40bb865d064e3c0c6eb8e971caa3bec789802508fa4ff496c432782ee117401284e1064e3a8c72e88c51e8d1386320847700fe1fd4979927511be19cc31284e11c9239644808e6889c3190446081bf1e72146c7ae445d9bc237046e38df108ee231211cc04905ea018c006845d004a37040b982391ba511760bb80ab009201140ea82f500ca018c230845d1d920c9c1c98ea288c33c0c6eb8e971caa3bec012847d00fe1fd446a92d91e261e043938f0e88bb191c23b80ab02ee4a8a184c30908ee0c9e2388f1a86133c0c23e8efa85eb41bc0eac0ab009201c40bb800907e20f9c036806705ee075494c828308c20ca452a82f514a60c2453042a58c9a0bbc10d82df1c010756038804900da0754142806b01561184152845d08fa11fc72c8f170a3a0c9a22ece5d1c0e2282152c06700d601b4022817708ba378472e8e111d462034152445d82ee0034022806d00d6019c06e85ab0b42117426e40dd9c1639646ed8e9b09c2009404982d501b9117600c80090d1e18e432f861f00ce01ac036804502ee1c4422e8dfd1bea36e4324802500fe1fd497988d511be4b643398e1d0c4a1c9c70d445d80da0114006817709c21fdc3fa880111aa488c6e380250126002431c800d032a065c35180b90952117492244e180fe407411c44618092019c036806b003205dc0048e8f1c023b246e68e4d1d821924012847d2712407476887f525e61a3c32f88d511be4b6476c92ff26423b520eac049015605dc0ea8ec91d8211f427041d58092019c03680ab02ee0754406846109c3117452c446188fa3a6c16a8e0a83ab0f9c024806707e201b417b80ab14a905de004823b03aa05dc37e84e104120124036823b03aa05dc270820900921bf4032846089c31384764825b1ce1138613082531d0111860bb85ab0b421184270417783aa05dc11d80db1b16368c10482551b0511860ea823b0dfa198423082eb0fc609841298e5d1d0218e41048049001a082c1ad88a182da38da3f1c1d504763934764825b1ce218e41048049001a24ec0b68e2688c3118413182611d6d11864cc8ec883ab07540ca83e7032e1f8a0eac1d50cae236c11d862d11420824024800d041616842d3936f10d60f0c3b284611e96156246dc23b11420824948804900d616ac2d0806309c1232648f8e8e83ab3c9c450823b0412012400691250c5a082c0f183ed0b4e236c0ea835d0e66232246dc23b0c5a16ac2d092910d0a123426b48c9a5121a0a104c03b041122863168177047616ac2d088c91142362c6c182511b1e4a4447788db26e6135a46dcdb30eee367a450c177119208ec4508e7111b618b494888ef1d16447c9b987771cfd228611d825704a63adc94888a111df0fc41f39313232239f2450ced911421db476a48a19db2196c31688a125d61c5c88f848d0eee3b12464d3f71d1e39c41208d8a841318e4160820882ef05dc403c00d006201220bbc1770a5b16ac2d0845380b614b2004c0091e3d0a96012901d0126037606e87f4842f29a405b8a8883bf0fc40ca819b0196033c01d82c4829b06640cd81e500da0082004c14d001237941f8818b858a053e0ca819b007a03220a6c1990336492c0a68e6103be3b320a6c18b0b56168426c8ecd00b6369c0a78ea703163c1c0a68107048e4ec4022807f004e05d471d851d1e61077e0c58f07029a) (q (ReplayFast.packedGroup 6 0xd548fc87a10f4636344c9861f24f202124cec6b713391a9621586a49d4703041614df5827a071a47dc83701b2219417042e7a4f600b447d42e385ce0f7c17082e301aa1edc6fa81c685cf0de41bd813d0f6e071c06a82e69d3f05141be47c18f821f1c6b74e9b80e201ec141867f1a813a5e8ff83eb06c52d4e2e48b529d27016c7ff4bbd88b22ef23e0c7c115a93a3e2ee857e9d1701a498c4e89818e3a162e693229d034b242ac4e7f80660d8a73ccc8f17622be467d4e379c6e33ea73bc3eb06d11b4642e88368d4f1b449ad46a58dca48b22ffc6a70bfe1a9273ac1fb059539b634c87ae9cc71af41654e619b66156272ac6bb277d0dd68f680d906ea16240dc4e4d856a1a6434f87b31aad39263ed8d6c9c8f1e7c6b74e3f8d721eca71dc3fd070138de6008211191d38d65e580d916ad38ce22c84da9c5f17a437280f1245d38ae1f183629c4f1e8c14c83f686eb063c8f6886106ea02326bdc5dd1af5388e6298a67169537b66f68c8c9b87031c6e147ef8fde20da710c7f110bd37a60768de89c3b0f7c16e837a9c37106c0dc488381de220a70ac199066a47e2072c0eb01c9384684093a522a12d4606c841b16a1383e42e882a9c172c6c1c08cea9c0f2c141c08c809c034abc00687689bfb03040104df9990e3ff46334df5827a0b7a6f8c68f058937b606c8bae9bd3039c0104de5842245426f0c14b0309039607280209bbb33c40a38b809bb7282c30f4697894a1a5a6ebc3350041374e8fc9207066e187a1bac2e106ea06ca6e3cdc71049373606a81089b8f47b40dc4dc38b9a06ba6e0c20906d136f611180eb05f536e618e8317178136ce2d184d69b5f00ec1b445ab85f2361c17e414f8b3216ac0a784c69b570c3c18b8c109b4f04f410782de9b1f019473e4d8780ca4d5a6c1d1d105bd35f619b83f69af703640dc4d77866e0da26b9c3f7240e0a6430f4c4597e60e045734c0b80be08c25e4c295005247f41614bc3813a0a7a5dec57522052eee1628b6186aa0fda5a9c139035d296e3508a5a96a3176c0dc4af981b2137a575c42907ed2b566b78a7d8fa6349a53bc15114e3176c0db4a678b764f1252dc0b50569295636e86e10c3d08de199823693eb179426e499d8406266614a82c4932b02d49e749938dbe1b8c30f498d8b9a0f5a1a3c41b068d1fae2e487ea8c531784314400788de001a301c0510c05239e32488e68a230654288464388ea190a4a6c3ff2605250632392f0833718ac0cd493f8bb64f8a0c9c40120f10646031934e8007012c00141158322045204ac193012924ee2028806923f178491748ef8bc2478228cc4090a31238e2df932291b7101c98646d98492488a1acc5e90db10bd631c82f482330d6408c48c980864802462c5cf0f61230624b92de80db01b488c48a1808644f2406d353055d201e2dc93e0900316e441393e08ff3491499b82c28fef089c02d82828fd7082431c820b0fc704dc0d746fd84424aea36dc3fb062e10c21c0c5b907011b6621580f1038d1b4e11286e324191a8e0ae90c68d2b49a40db468d8372192e0e2810e8c5313742ca85fa8c0b176c0a381b68bfb0c6c47e45a1884e1b6a296c2f905fa025c86245198b76069227fc6bd058d13de276810c89bf05140d944cf80ca4ab2260c7cf1a190dfe1bf84dc89131b143d9446181a634321c0c0b303490dfe957806709ad0ca634c871c825f0d8c09792a485eb00ec160820c85e712ec26085ac85bf0e041ec837e823304640d642a58122179424892df0b8a140c26f42398b8a127c3f241f79ef608f47bc41f3a0d641fc1208f7c83ab15c42b7856b1a71066e1a481f6800f0164003417780d6250206ed28d0435036e3c08dae81a3018c079402980520344403800901b60bd402440db81ba201c06d8177001216842d3806100be020402d805d0ab2066c17a80aa83370f9c1f882f7032e295451e8a5d028e393472482d51be90376403852d010d036e06d80dd00c2123c0cd40dd83aa036e01480dd00124cdc06d41d581ba16ac2d0814d03374e5402440dd892a03720a6c05b09b1044e02c84ce81bb00a4068c00901a2036a022c6bd019500a600481d5005211ac3168629223e13840a6804500ce1462022c00909c205340ea865907e20f9c17b8461065100a611c80dd02ee00a408980490156011400481d51bae009403f87f511aa41bc0328e9705de0a9478540dd82ee13840148113009202ac06e819b00120754316934081bb011477d814d00d6019c72c80dd02e63b820cdc4a9009202ac01484e1001207541f883e703e6066c0a6806705ee29f479693ee8337012402280ab022600a40ea81770012375c3f5802500fe1fe4445819a83e712a402480450156044c01481d502ee12242498dd71dfe009403f87f911161c4c27f419b8ffa3c2a089c1d50226009401382390d1a36f428e854505e5044e0f9811300120754316868f0e2e066c26286c6833713840898009032a066c06586c50191044e225800903aa012408982a58d1e1c5c32a82a4822701340bb80ab00fe1fd446a87f7009210dc01481d50b5616842cc85a705be13dc03492a30bfa18143258de91c2e398c34a80930fce044c0b986d289ef112c46493ef0db10b7e055804900ca0e4c951864b1d550a962d585a10d461baa014c1d502ee00241528ebd05be3b0427b80291002) (ReplayFast.packedGroup 6 0x90c7d64867884610d23e5c7c317fd0bae1758c908f83198437545ab8b5633f23a3c7470d821eba2d5c7c319f113fe35d871885d71f0c64642e781660682075c30b063e3232053c0eb014e108c21581d884cf10241c04233881247da101c45b09b5029e3e082e701d610cc075842507ca0f8c17580eb0842029c2a9820f0466466c9d493a50462302c32d8069084210941018c6717ae2e0406c82668407080c71a8b571806051483387b720c9080e27f826701b24c645d98ba700f2080a27fcb6b1e722f2a133c30b1c21029e075842507ca0f8c175826701d61094210840b07ca029c2d58c6717ae2e0467e830b01b235ec4198837102e205427f8bd700f2042436fc0a516a513fe58d84090a3213fc70545ab81d610941f185ab0dbe3c0c5b583b100f2051486d88671f5d1a5e94586970c3d1b7e0538211073916ae09a80a689ff029427f426781d610941f283e304ce0bae0fd808884cf029c0758421084a391c6c782670fae3a9c10880d91e5a41fa133c0a701d610846c78e4701aa3a9c1088f2d1dd9080e3ac814b1f3d03ae10181d901d60a5435287cb040703ac0538ef1086a0f24101819505d61994330822f0cb604d493287190d320a541e48267244e079407480790b5636d43ba8da48b5738546fe8bc885d70f241e181e5052a16ac36f92648407074c0e480eb1de210d41e483c3040619847624203832e0a541758d8726ae16ac0e382031ba6167c3478bba9eb31d446784dd39ba64a5a778c0eb241a1b9493280a68407003400a8203058a0b0c36180ca9b070ccc1cc40eb8f82029c0758d831de23d4e1e483c3181608c40348863073a1eec6018cfd17660c2c03c81451f253d3e03d8571030d3c1e41a807b0ae220840c34d838f820b9c07580a707920f0c6c18f07026a3a5c1ce8f4b80f20c2c108890b00ba1eec86c814517653c9e1858211121645643c0878322ae4b5c8aa4f0787860f2474b8135073a01e4783890a9b0703ac1e180a71d2e029c0758f270792360a793c3c902693bfe05d8dfc9d2f1eec67e4d8380f20e74866890b861608447d6464b92161eb21cec7bb19210af615e83f6872f3f1c3d38fc4826b1eec6014045808a0b0a075c7c1086a276c6c1839703f60e74199822706c6076c09a80ea873b10d40ec87c1086a360c1cb81fb1d2e3d2a1cbceff1e4e0764325833313b608d4332839707393c9e6398be3061608cc11893a50cb601a479380d91ffe2e326c1c7c1086a3d3c66b81d906660e644ed8d829e9f10d47a781fb04fe076474bce970f82276c0ed8f0701d707ec0754f4f8f8210d46398be304223c0e1858f02825f37a47ff40eb81d647fc1f5812e9e970a1c32d864b24693d067be90010206420a79ecf351b22097c6d24f3980f20ec40a28f949e4f3df479390809e6b363475d82631d95192e032864a9e633df47b280f91f7d3cb6188830b17fd3bfe02f8efe9c233df47088f2784c6421a791c05d02c13c7e75d8e910496363278bd26d255e0b1a787c4591e17179426b4f0780ba3a4a781c3b122a13bfe9d3939b010a08041b18efb87d60b0a74bc1fb006600c474b4ef18f76349a730c5e51cc13b96332806504693b5602d8ecd01093b4632b87629d9b003c0794eb78a32478c0844ea78f9e323273fc87b1049391e3e78cf89b1f1f3c5ff486780ba219c0424d8382b20e5e0a9839703b5219e1008e7e90c708c49d2864b80d23ffa1cbc197072e4a9401083f7017616a40de80a2872f080409a836285cf349c3dd80a681d7030476840a78f82349476684330f82349476683c9078633ec60083a51422029c14a80eb1762074c0a2819505ce0c7c6b586df1ade0e5c17c42e78f82349476683c319f603ac5d88145074a0b9c1078d6f1d1e1d4c6c142e7814e0a543e08d251d9a0f241e180eb03a63adc6aa819519f62ec420b8145180201e4508920d05ee1b7c06a8d6b036613b432540eb8f82349476683c9014e0a54600807905ce065c14a83c319f60f2450888631ade1f0c3a98d6b1d4e1b7c161922701d6363c9cd8fc890c7065c14a8c011422483417b86df1ad619bc3e18e471c2a2eec76a92911f850e5e7478753041e360a173c31f0d4a35aa133c3970109099607882f6814f1f046928ecd07920f0c600807919f60e946478e37061610540538bb11cf2051441b883510aa21fc133877505bd029e3e08d251d9a0f246008c8f06160f0c03c8cfb1ade1d4c0538c0b27523f22053c7c11a4a3b341e483c3180201e471b8c8f061635bc3e18d6b19f61d4c0e48b49032e0e945098a11141e0a841a08e9122b63eb43b2808f0bce3b941fb8289052e029c06a81c7006e4f72053c415061601e4170907f10c6219c0de88530fe243641328267021205240a080a705cd3b9619b83570ec6456433a878122ad3b363e08d2511d63b945d88ecd18021f046928cfb086a108c6478e3701b20c2c776c3b11c213ba6031926c9dcb1f046928ee1884a10d276ec05d20ee00440b34ed980be4d5a76ac29501d603941cbd39b072d1b7e4ce86df0dc6374c4c94ecd8f82349421a84251d99374e3d08dd29da306a405d8dd706c53b360fd87c11a4a10d41f183e501130d8c04491fe9d9340b47e080f521093b1607892269d7b05648f847c1885a1f0275bcdc3018e0d6c1614eb1a5ba41da755c2950d493a9e4ce82950402)))) (q (q (ReplayFast.packedGroup 6 0x3a0627680b5022139f603c8bfe9cf34994711d1251add35ae22c88db8bca3a02053d079014e0f0c3a540a7814e1d2a36fc0f11c6d0b8e0a58145174d029e83c80a70392236c1e483a505c6388c67d8e791ade2ec420f85dd1d1e1d4c0a28835107221fc48986df05be1ee46b5820f0d9e035417d4e23a0f20f2488c926520f20f2405381c911b60b8c36f8e229c6f1b9417d4e238f763a5c5d98417028a35ac06a8daf8dca29f26b5c109038a06ca53ed39f05f5236e1e490d0872f208441a40a7a0f210cc1e482e303a6436c83c83c90866434417180a7072e33ec82a8c011cf235bc3a98a7d11b640cc7b287810f0640bc96b902c94fb0d7453e8f65206a40649958727204a1d8c1218657205d29f67988e37001a3f2473e87271da22f221cbd079079210cc0b581d321a20e5a46dcf31007236ba1cbc0a7219e101c53e8d6b24920fdc14487bb1c4620ac42e82b50d321e9c46d83971c6e40ca46dd26505c61cd43dd8e2f11b549269248d8ca1a3029c8688c5106263002868d0d1062604d25f1c31317c541e683c874aa52b079c0f282f89ea7220c7a9528d894a1f92944c22505f54a1e3ac87b8a50b1e8c9a152499c6e374291fc6e70dd2187a364c6130d91441e0ac81530041436e1f58f2781e20d64793806905ed41e643382e29ea70bec9ea822b004135f63d08d7c9e972c6c3a98b4a9e833d045e0831b17fd3d06189831f189d3c9e79382fc9e634b0c064801505364f54793c2f70cc24d5a75bc5c524911bd61948af70166310204ec09d0de929f682a87bb20411d2e3a58a7c9c6f4e6c0188015019135ae88c8e7898173cc47a080f501fa40aa431c10901aa441a171c0d305c50ca605892b485c70b8c19481c910c629f683c8d6e91f719fc38f486385c60ca40e4874b8f7629f2353d3a7273606ba194c0a70d4e0b8c0ec83c91eba10cc1e18f79219e0e74145906511f63d4c74b807904223d2c48593a7273606bc81285cd016a48fa171c6a703a6029c0ed83c907863d741718e97073a0ca46b78c011c6e1d4c03c874b18163c9a3a5cfad26263f22194c42510c61eec88c8f2718050b8e05386a703a6076c1e483c3219e10941d287430e963d741ce828b1d2e0b8c5a590211ade499488c90db01aa3ada171c28b1eba1eec3e18a111692415471b8d6b080a17a452a82e310ae0ca415a4e979d2e33ea7fec7571ff949f628185270aea4cda93dc0b5205949e628585aca4d347b443081b305c204f492ec20f0731488e3a492b0a41f20d486ec82103092b5626e84db094a4372353c0d30d4e2b543e386a70f7634928abc4a50d9941e63e38d249ef7127c26e86dd1ef53af62148ebc9d4f1a649914dab9b56488c63948db9ade236c6ab498d989e1f0c62946a781a61a9a3ebd1ed127d1a9e4c6915703921a9c3eb8bb08d4f029c8ab81c9131a41e475383070516419406c92651ade35ac3538d7a800f188c003505d90720f824c6d157131a10d41f192b09cf301e4600498da2ae07244c6905d176126368ab81c9073a263434c90d10e6a1b7c06c828b060e41949078d6f1cf235ec419883710b2205443282b302120b840f5820f1d35483e20382b510ae21748f68907037215ec3d64e8585020a1c02f9234931b455c4c680a50392434405a920f1d0a2e82907c39d01b24344145920f22ae072483284350842490441b886505ca496e367871ca48335ec57c8cfca41f0e740538307219d39e68328bb11ade30046bd80d9241d23ee5d88e791c6e23ea907c079245926368ab839d039210d41f1842120ca49045d88cfb1cf235bc4c68145106a1d4c1da83d5241d490605390cf080e41744c6c0a70e6a490483290cf05160c1c8ab837510ae0abc0f5836303522632920d0cf05160c1c9208bb119f603641da90271c024202920c8db247f1eec6ab439d873a323a916c1c5021148062e59200a4470c3c1838c2ea4031ae43da51fd9c1e0ad2171c41d10c221ec1714215885a076a109c21504264b528fcc06302c147c61458415011a1e646b751e7878201e40c451db85160aba8c8c05b010945c601e92c2a2b3179c0e345398b1614e271ace491c69455e86681daa27b1f0c62751298782061a892c7c31ad5447e5a48a5b8f762d2a46dc40711b64b3452d511980f204d286dc40514ce20ac42e8a5b0f76285c86d8d56a20f179c0ae81c6a1b717a452a922ea1ab198c3b150d1814e433e62887bb18a5433677081d2a18b105420e8cfca1532d2c841c7c3168d0dd68f683751af633f283dc6650ec541e66288c530f7a313a838ce0f055d096612c91568c9720bc3254ea79d4e323a837c0b11d6d419620d841d176541763dd8bb2a0ab31440588b48a0432d2c0588c52a03b3ebc7d082591f693dee26e86e125f93de609a8c009ebb3d74183830b17813d765e58313182139263e38e489e731a649df4f2d9156205425a810d093a4f1a34ac5db0d293c0e8f181109de323fc0c44bc9979244748b88fc297932f24127825b220d3bb644193850dd2008411783009d8b018426d4e359c6a348a749c42903b1391e07a8fba86c30d8416081ae9c6b1f0c6934089879210d40fd83c907c60f9421280889c231aec705d05d086916663cf8bbb058a16641ae87b49bfb1e7c2e788c5277e0d7c1ab92a1035d029e06980a69ba741dc74980849b1f0d5415e4bc99f46) (q (ReplayFast.packedGroup 6 0x1dc0958c011806038c0a087ca825704d403bc0e305ba01dc0538141261901de07182dd00ee0504854407781c63de416e83bd0802122403b8d5719fa04ac1c04115822a20a203bc0a7091210040c690c5084a1e6403b8e0718ce209441491e9065a1d4c096887b10ea0f846fc834f06960a2439a81eb058a0b0c2e3880924f901de244807702831aec98b40778f3210048628077062233e46a9832d0ea60e040598825260a21ec8534077a18a1f0c0968799080228245068cf91aa60cb43a98381016620944158829260a21ec40a887505220a4c1be837b069e050416d873b0e6e042403b821290134bec01c92cf1ffd0b7605382dd14b6332237ac03101950f6e30586ea85bb447c0718f79084a10d41d282dd1cf10e7609683da85bb1004862839d1d2e04b419683db0f760b7441288710702067c1a58d55014a07ac73143db880235bc97b921523ed0b7643d890d065a04b4200818d0f321eec3a9808d06f6387410787b90af6064c414882110ea0d3c1a5878303d63a6c0c440e383b6074c07182dd17823de40538c1b184e2bdc6298401031a1d4c0538c1b07521064196879907b644f22fec67f0e410bfe14082ff0509162e2ed8d6281c7038c0ed42a3875633f2071c2dd08460a8c05380e315ce2c3c7bc81d307fe10d458d83a5065a42a471f8b4b1e961bd40678799083217f42c547e78e4e1d8a2fec3a501e21b7c1ed8db704e203ec6ba458b96362d2c20c87991e962c3c1968dcb07b71a94180828926c5038e0e982dd01c6219c1ed83590dbe0e346d743db90ce1b9436f82730e3d0c061ac8da70dbd038e20282dd08460a8c053830101c60c6c7a08f79086a331c6a98cf9074a201c095c32d105204b408ac875261d038e053930d05460b7418080cf01c602c46e78f79080a16ac95883db08323932071c1b101621014166898312fe2ffc5f98c450b721a7c2768825105617f440a885d115a3a0415982b5096a011c0f783df051a162c0718359101204f43f3812b02294ac60c684231ef210d41d285ab06b203c4196813d261221ec04683790512083c17b4301884602c420280a70b961ec439a830106363d047bc8435198e35b467c83a50f321064982812d129a48540cf4301884602c420280a70b961ec439a83011806332c7bc843519fa0e94196812d0d7f4ac40cf4301814e0c04193c7c3198d0c060588405064e172c3d887b30d7e1ab434c84230f3e065c90380b1080a029c415885d056a0a241fb872b06b203c408e84b9247e06b411683009ef310847bc42dd85ba074a818c6590c3d3d763e38b4a931b172c35c932285bb0b740ed4329a64e383c40342eb877a402a16ec2a3084a065c3cf80a705d62bdc5e08c1b1822314c0c684010f3210744c68e3f086a1bd462080cf074a0f1c1c08c27104a0cb43a9887b011a0dec14482dd059e0fdc81890350e5e4822175c2a3084a029c1758e3f0652033c7ae8ae7161e2c145a583ff060e0a2c3cc841d086a372c1e38b1b065a4c6e08d93198d324c5e2e3921c9ebb0a8c1758e3f014e101477083a51eba2f2c62d8e07078e20a40968c6710ea0cb4987c34f26171cd486ec5c70f613d762028329014e0c1c14590dd19763d7440350dd86520c1c145812d080a067c7aec82b10ba171c9da82b485d70bac854481b90ea206a175c2a3014e101405882eb17a62f2c7ae8bff051604b40cf882b10ba0ad434c869f0f662fca175c2a321ba0bac86280b1014e0c1c985930d998e1f0c665530b8516101472687990f864c12862d0c518ce10646485305831a33e4096832d23e320b40cf50dd884a3de2726c4051ada04b40cf882b10ba393282ac4231ef30f1c21a4dcd9b9a1682711c41710f647b41bc81b3041e035417b4dcd87d61bf244cc6e527850a8e15181d2880f437441442a38546076a176c40d0db50276176809c85473de420390551692226467d8e23014e33241d5832d080206346288425025a067c412882b105221ec40a8875069607ac8f88c8f1ade1e643a9841906f60234107828905460bdc74d8dcca3e3029c664832d23e2314244cc3c71c4622649828c8e9133029c6648c51169241541838898a6132094193530584421b7a44cc12d077a226217fc03505fd101e2038f78a60721ec046828906b203c409e82f7041e0de297ec82310f14b5634c8720880f3b841d283c7080e029c57b8c271836100496f812d065a4b52203c0a7080e296e3dd8cca880f296c2038a67105221d43dd92f799fa0cb439c812d069d4bd614486a4a5e300ec977c6330415204e4298812a4d339f46af812d032615ac77850ad8c660b2a47cc41b24d1226681388f92159225644a8898a5c321cc1a652df8b76064a44ac89508614b5e019813a94ef105c53b52d5905221d439c834ea59b0a542158f26a487010c92152bb905221d41a552b58066005c09d51d182a2176c1be91d1036d4ace059864aa56348541a752ad8022005c042464b8b7610243258518a54f0b1c16292a18076486a94ec01d0026032a7acd29d1eb233f294ec7530eae358a94cce8f1ad9391e8138e472101499633f8286a4930fec15a51259f7e1c347e140a781a6029a88cc5050b59436e00a800d019943462ee841f036d433e3a487aea0f303541014933883e24ca6d7c0f11b5d3f2601e80cc875b0eb436d4f31a5ba49c2768c6e5245d) (ReplayFast.packedGroup 6 0x14b608e84af8e5e0cfa134c32d015f105c8e840778c1a076403b860d1ada02bc38082691cf212246ab84ed277e1a6446285cf0f3e06545d98c03063e285c0538ccb00f20ee4257829508460fdc1ba832b014a0304088880f103223cc3958cfd067214b433787148e57051471144af980601e42768bb3063e324483280d90d1a043c2c3857b102222ac257432783020e5c0d942698e0201dc6b680af0e56300c62980a719960ee403c88c50e6a173c0f683ff063e0c9c05281af024a0d4c43b887910aa208c134878d03111cae03b8d6d0f9e35ba380c1d30c1b01dc3068e491a4d18360e4860d00ee35b40578c03063e029c6658b4b080239e42448d5709da0e04059882b102a4f32306ce350392029c03b8ccb015e300c6298d6d20420c9e0f6831f00f20ee43804077814e01dc19345ab8b9203043f143d781663c0c1c0438380d248ca03bce490f8601da1bac1af0c1a0b0a094c0d90d1903ae20e8d7a80ef01dc05780a717fe348c50585ab032a39e43cf88c5277e18d409480eb052a108c1fb84350e560dd41e64129a77e231431a85cf0f3e02bc5ff83bb0392065403b8a0b015e029c73e8129084210d41eb829507ee1cac1bac38306e90f5e5d7841f191a37b46bd8837102a042405283d68b5701dc0578bff168e100473c879f0912354c05985b9070220ac4148815104221d41dd81d3032e10942d580eb1cfa0a54096818907ee1e0c195834e8b572ffc1dd80a7084a04ac73e886324d10d367aa82070f5d01de0538077064e1f0c73c88c50e6a38d405787cb189e0eec1ff81ed0fe216ac196834c8fe3313c0f680a7015e23147aa93bf0f3e10843f88421189e07b41ff8a0b0c6a1a642e7879f032a3d040e48baf083e201c15982b1014a02d414481af1aa60fdc35683390676376c09b8eec900f2ebc42b91ed0c0a369c6af47f1832a02bc7a0880703920cac6f683f720d61a445e147018e020acc42d885f10a61fc4134870d279d1c06380870704d2204c9e7434d869a21c48f681c925322eba403c1c9141101de05383271cf202bc7a087c300ee2d1c627840101620eec0f68df91aa6201c415882910ba21d440682b30e6a39b26fcc077189e07b45a380b10b961ecc3d886990e6a0acc42d88751bc304b49c947158d9e1c52057c23b015d0a361fc834e81530a3405482b49b9f10ac9814db782ba0d626d7c03d0ed1296e2848556942b17243f24895a1b64e52167c2cf06f11cb6331872c8f5b139c088479d9d1e1d4c3cdc83510fe084a27bc57103110a8e14583ff0fc1084e19683a91d3d046e20187ac815f39e444a81d900ee4efc46285cf0f3e02bc24486af1ef2046c31a819508460a5490383f70e56187c112923f2419046e05390c50b564c3419683bd023635b46488bb31aae03640a29241106e20d440a882110fe13dc1be80a5035e04943bb818482370ef415140af918a4efc2e780a71ef202bc2118435074a084c1518c53023635b225fd2fd069d046e356879f032a481c31a87350b9e1cfc25c822502360a241bad23f05f1046e0538ccb19fa0cb45d98417031e0ffc0ca811b035e04941a7887123da02342c4857e823733f45d98145014e332c1968417031e0ffc18d8699014a12fc08d8e4f0fca0592151c0a70f8604a2109c635032a1b2c347829d250a0bf408c81ad035e00443b44129998e2ebc67c9299065a107c3a9814523ad02be7bc93bf0d32231439a85ab218a029c52d8c531996285450c8d6d19222ecc151831b07fe0a2c196818f01b22be41ba8833106e215c43887e110ca4c9c158834f0f361e7417080af015207c4094821294b71f0c52d4da78fca08e425286ca9aeb21cc1a74c4587520d3a52dc0a7198e33e41968a098f32029c6278c8d1bda331c5d783ff05164194499818f20b9225603b81c91c6909960fe8264874f0e9c44a497f85861a3c31c86c69223007400c80f290130f7c195925d05c11cde1d4837c8e6310547d846bf8ad63782259d21503250e761fb81eb06560d46200812d2576064a132c0c5058501de0ed807703a5038e398850b067d01de132807701c6300c21183510f3e029c6658b4b08020a540cb873707ee0a8c1958141025a35b41ce8d5701660e04276882b105222b443a84b2873b10043628323058e1cd405286be86a3029c66581d316961cdc67e83a9073909961a880771012074c21580a717a62b9c20080e3052a24446228f27077a04b413249118d8a4a9c19142658f3e10ac14a819707ee0cec1958401130220a443a834b03d60b1435786c10c3e08b4132480983a60d44600807701c60a543de86a517fd1cee110842724190a4e20c82930eb2052c488435186a2076a19ec7a1067a0fda2e2c01b0022032a1a8c1d301c60d443dd8b490282420a1a8c07701c6029c39d8141064e038c03b873b02821714200880907020d42404c0e300ee1cec0cb8423052a1e7c1fb81410e6e17141958825077a10040c684230f3220244148875105622b41de840119d633e4059812d09da12ce1a581eb13321a64259480988324c0a2e2c19708461e7c90386890b891cee14a86a51cf117162e281970bd203c424f9227247e1e8488c4737852a03c42d044f7862213da1a8c7c31aa50b7639a835085271764943407780ee074a148c6bd0e4101de03b81da826b078c0f28280825710941e6843480ef))) (q (ReplayFast.packedGroup 6 0x14e13d805300ae0154782405780a609ec089826d11363a9202ac27b04da09dc02992151d95014e089927511aa09dc136823b07d20fbc2a780530732015c32486d9068a086402a928f05de38147798ee7037e134c76f42198f42167c2d28e531bee0864735844f1cae156402c876b05de197473242199cb60dc49c38218868b1b6432483451ca637dc22a8e6b06e2450410cc2191cae0b5c2698e6488ab39ec8938e56868b192494792d91df239ec8938ede80af09b4029811324ea392c1a286471d32015c47a405380a619049424053847609b413b81130a9e23543d080531bfe1b6410d821d059a0db472884550cc615543b54455a4ea08ec46a82ef043a0db410d82cd0db216a43d0859f0b2e169422a876b0cba238470b44558a5211544708e089ca30db413b8e5111c23812728c23b0226235430388e11c3d37fe029826d022649d41a288f51d310d1613682771d2a113c9234053868a014c227c6632509014e1a2823b04da09dc089854f11aa014c02c919d1bfe394416b844f1e19394611d821906da23826ffc3f307d237fa029c26d068a044c93a83f307d2014c6ffc2f9089f197494240539d32014c6ff844f11ad0d1611d826d04ee044c2a7927511aa0d14728919d1d32014c6ff519d8db201647044e518ece08ec72882cd233a016410c83711e2946761f783e907363a640de8165089f14a42274e5187de0fa41cd88e08ecf3b7c02c8e94868b09b413b823b0226153c46a834524ba1b6470f877d1c090d161f783e904da09dc1cd83f3068a23822a7c8d51d223aec3b38e510efa3b6c3c98ec71cf6153c75f919d0ec9044e13b827b02263b2c75d87891dae1e4c28d8ec68df31bdc75f865f1da5044e46c827704da09ec11d86f91dd63a949348f05263e09ec136823b04ee236437c8ea524d23c14089827b1e9249a4782826d1d4a08ec3d082d71e864cf41b69208a50b1e8c3d081e30c7e187a934c27b04da09dc90acea51dd61e8c1f985a90f420fd42cf83e90b2e0fbc0f1863f09161cb430f8f490736197c1b882f91e860b5c63046f98f4616a41fa859f0b2e078c37c863f0e5a485237cd2690df1191e32386491d3149a63d187a103c618fc30f865d2429497674a92478efa3aca90ad21524831e4c3bd8ef8a42b48547738ef90a361dbc77a52158f12485490dc77d1e75485628d877d1ebd1be637c8edf0f121e4c788851b1e011be637c878f1de51be632386f90ce618946fd8e951d5e1e4c28d8ea0a41f18ec88851f78caa198414140dd8c9203728f7c1450afe0ea490751d7893e491a8e8c35d254146e637f8848a33b0db48a0516586da23548a04547804a091c2a3513d8096091c03f48438ca6210a895c23f1f65447e0f683b92229166e2cd85fa9577447c55884e31575447e27884eb1a6513be27784f5155544661f28434a22316f42b991eea21b08cc9a281b6a1cf10040d150c780ca4faa766c7510a790b9e7728ecc833716e4173402f805e066a862c40127bd42c61f880290d320b1a406c3ff101942a62f293c0a14f0ffc980490180b22402400c405100101ae0359396a107095411e9164867b066419e505d882e107c63650538afe2f72823c54d1e7940867df824122a5407642c82b68bab17542eb85d31759401628d83669f6317542eb8a509f0710443024e1b81b2386a7b0cc0b01f603dc07f8f6a9eab167c2d484dc9e9717942ac4f41820e04147b04f3d80d611a2531c015001a032218ac31514c53cd6333861e9e4f00f42244f039e4e460a764cec91e063e0c0809004975f2ebc79381071f051a5e30f82990d2d3c9e5d790909e0703dc07d8f6c9ddb0c1c6184ecda21a431c9d44235a33608d421481591ffd3a8e2a986a300d9006e00d801101993a7e11e82531f6539360f18e4c9d37173c3da443f887e187a74bcbc916c23b2c6c6824f1d2139b67368f349d13167c2d484d69d0319649ed41338a0e04ca73ec07b030d375e19b8dd69cf3116c3344e778f8a3922736cf3d04ba09847754e4d83ce0b12724cabf09c62ad2711c699005136ce6d985609c3b0aa4153904684973efc12591529c0f3d9c7dd81051f9937e620d8c6c941725e418b897c8b2316445054ded8f8a2fd26d3c1e31b4d2486922836a860b1f5c490830512391f5e18b830f13110cd63eb88ca82670cd40994ddd8c22186c3664ddb806e112259ec5b30b6a16c459e4dd78e8644ba007c00f001a03ca28bc51720a5369e0f2827e9af746748dc84771fc1348e41881b6849b348c1268d7b0486096c80e424d9a46098c126901c9af73e9412791089a47348c6bd823f04ae40726bdd15f04823f3a691d12b2222092c7d44c8d8c6618bc95582cb058a00e473b4c4f860e31c25ffc195240e375c1fb4baf81f603fc7f04b478d7a3a22505c59509ad1a7e8738fc102da42c216dc41b031e0b6a194c0b70d3e0ca2504c41b0c0923ce32b860f0ec5218e2e384b90f61216e11686e905f5215693b8655256d214e109832d054621f240cc56b028e483c302481388321e7216dd1ed10f602340d982db06f1203e03b8acd0f862b22327c64f07ed0b8e1718ddc8f37105c3cd4807876a061a3f8c63d0e991f8e1e383c9067d1f2e02d8ecd010d14b638091f8881b07f47514395872a14b21d3c40d074d1c5690d820b0c721eba380c01b002e03ca306d2e32235) (q (ReplayFast.packedGroup 6 0x41c388817c8eeb0b5c3b341bf8ede1e1c6da81bf1b411dce029803500c202123b5c24f009603723b3c2470202012c9a4913c8e0b195474446f9a52e3a2237bcdfb1e991bce3e787c318111bbe3d08665071e1d8a0b3c011001a0e340b3468b95a22b3c3df8ac88cf300fc998463d8eea1db47a2411388d64914089863308d6014c34386850caa18f4104871c8c7b014c46485a90b2e1af426341138d1619e431e81131b491a2e31e86792502367423b8efc8cf319e402d859f0c7a16a426c467988d6014c89d463d88d619e4345863c8db30b5c5e6468b80a64b9a33cc67908ab13040f1863f04de3a9402988c91d96091c22a467988fe1dd42cf81e30b2e1e8c2d483f50c7e1cb479d851b0f023d7a329c7a30b520fd42cf859703c618fc396851b1eb61dbc7ab463d83c618fc2cf85970f4616a41fa872d1b6a13046d28d9d08f2368428d85338ede36c202bcdad1b120fcc1f482f91b1a092402b44c183c618cc2aa405785ae2f1a029c0530982015c13581e30c7e09bc76f817f02f23c0428e8e3084df1e8c3d08f3480a7130402b826b04de014c3d187a103c636946c88d950cce187c31e85328983015c22587a30b521e842cf863f252e135a1c9c7110dee3b4a08bc6650ec1015e02b8393022e13043c08eae837f1e840df46478b3e078c31f85970f4616a41fa872d1d6613043b78eae8c033a742608eaf0c4a11dc0268941020e237c979807f004e1474712411780a6015c08b83930982157e3c08db08a471c446ce41bf8cc6152c3b041178726045c0df84770096157a0dfc11711aa23641c9864900ae08ec3d0879f037e148c2a3d2850c7e1e8c2d483f50b3e165c0f182ef0c4a3c4479b872d0ef63d7a0dfc11711aa236442792f30726192402b823b03c6130431f928505de012c3118625037e3b5c7888f5108fa151c24393371bdd0bbe177847d0ce61c4437c42ef8f4616a41fa859f0b2e3bf4794872d2505045e02583930476045c23e84771d861b641778f251dfa134c70644c18f421e7c29141178726045c1d7c7811dae149428d8e2902f63b1a08bc04b0726192402b823b05de0ebc7928711020e045c1ae835b1eae3904312802702fb19cc0be913c822f012c17786d91c3218fc324821d06da1e8c2d483f50b3e165c0f184c11eb61cb478684fd0a8e37ac17a8f4d11ce236493a884302963994031811689fb1fd493a937f1085130602582ef0f421e7c3b784fc822f012c17a80971e9a492c473811711be3904979802700fd0ebe1c986d9250a08ec324804b043a015c3d0879f0cba18049268547075e191c260876f0ca619e417a87f11bdd19e63d0879f0fe23d42329c63f0f461e7c1ae81fb1ea237bc26286cc8c8f0e4c02b804b0d1618021d7c04b0a8e0db470f8f2b1be61c44083807f004e39141ad82f50002239c46c9275108614a40a583af1cd51806942865d0cbe1e843cf8f150ede3c44291c35d0fe113f63f88f5689831c1447343938982015c13c80531b4a3a940258ecb04761e8478e81070a4613f47a184d31e0a4cf41c9836d004a009c9048de31c723d2404b83770ffe397a27ec64d05ae0bbc37f93991096222c47484fd0f9a1802291c5a90b3e3d5426c865f25091306235805704f2014c6d284c10a46044e0898f048c0f1bcc4244523a48a4a1402b82791d4a014c6d2823b0b2e169422a865f11420d741e2835b0a4e15340b28579037a247a260c05704f23a940298da50476397c2918f0508aa22841ad84c08a4709e40298da508ea3cbc28e84c182da38e222ac2a1250a012c765865f1e8611546f182c11e7e3c74379810710911156942865f1e860a840258ecb0202212437f8f1c875f018c08b852280af4a1402b82198cc61974744411388e23c7202bc11300ae08643bc8f4880af181c10c83e907de4a1433b86570cf219541cd805707d210d41d78ce70f86338a1d7c79f075e1304685405787de0fa41cd81e30c6615542cf85a50c8e3c5402b85570ee61152323c4750c8e146c3bc87851ebd191e3bc8f3a8c0f044c10c805303c6369431985551b2a4a146c4865300b2363411d83f307d20fbc32b8655073636d417c8dad0c0e0dc416b884f00aa227c97c45558f461e84818454f804a009c6df45338f1236c222ac51b1e21113e3be8f14885f4a1431f87a30b520fd42cf859703c61cb432f877d1eb61bbc000421980a64a1410c8edf04db19641424219a50a014c6c8823b0896044c77586570caa3aec77c8219109e227c89f8ee70a361db477a411380a619ac142405787e60fa417c8ebf1d323c341b882d700ab31943a88c6c80a71e841f483ef04da09dc029805702260e6402a90d5085e0fbc1f483990b3e16942ac8764885f39ec28e844f1dbe10bc72b444f8a3a146c2378ee30f12390c0b78e6684333a54779876705dd0156089805700a611ac13b826d00aa08642cf85a50ac200d41f7863f0892146c28e8367041a370c2278ef91cd605bc722444f87de0d9c1f483990efa3a547298edf1c5a0ddc2998c99025a2c62217c16f1c61086610c92411e010d1690d8ee68227044c029421988e611bc78c41bf8c4a3ca202bc05300ae044e235803524e1015e13d8ecb04ee3bac217827b04da3a9413b8eeb1cbe0dbc1f483f3006a014c23583ef073241b417b8ecb1c260b5421a8c5e80ab0184029846b246d) (ReplayFast.packedGroup 6 0x1b2a023c04701fa11f403f402d854e00b425681f524de1502013c2ab0c0d009634783db0d8d001e01280071e324a14029924300963b8c1ae8f290f0e1dc4013404b8efe1e4c013cf2b0cae3c72012c02500a6490c1f7851d20090096003805324860d747948027250a00943329282804f4a14012865b004d0096003928500a623240128f1d0caa124c922937d0d0d0096012800700a63cac921835d0ede3ca2013c0071e390096029924306ba4a1432e86570cc6001c0898ec31dfa3ca474e8f1d1e4a189447b400780a6010c2d4859f000e009424a8453011500969428219004a009c9208025068a009e003863f00a6165c2d2804a804b001c029863f0b2e16940128495004e012e9308132804f001c01284971d96125479787731e0a4a1431f81130f461e8477580270df23a92013c245270e37ec7a4865d1e850096003877300a6010c2d4859f029a022a003c0070c7e014c02680250cf2015c0258455250a190408980531e123c1471882090caa196c0138dd91d7e3c343ba8e988097015c029863f004a19e4921835d009a001c942864111920a8408987a30f42078c0258f091e2238c41048625004e37643008ebf04c21c440be82ef1d32237494b886d1e1a0c94606816d059a382472b838d2749012e0f1863f04de009432392850cbe0e4c029924300ae078c31f826f0cd618f4300859f0b2e1e8c2d483f50e5a00941ae804d000e190446482a10226012c311807f25e6237c2a386730c4a194c4248ed680af014c921802506ba01346ca8db1098206fc6d24025809a4a1431f80530f4616a41fa859f07d2165c1f781e3004a36546c884c104de1cb432f8da51b120e6c6da837100ad00960269285004a196c33386651e0a113c76f40258c02013402988c905424a1401284551e0a3afc76f8e990caa097402591b91e190096300804d000e4a14320811300a619ac73682e904120ebc6ec8ebf1dbe3a6401287670efa0b5c78a865d1e190ebe3358601250a190402988c9054218fc08987a30b520fd42cf859703c61cb432f83930c9214cc1d78ebb1de61dd474a43afa48e012c3be8edb10923d6a174c05311920a849428f091d9e3bbc754865f085e012c4248f4c809b112c3d187a10c7e1be4942804d05d2363429186ff1b4a19546d642e9809a001c08980530c020ba438886ff075e3d347568467041211742a743afa50a044c02986551e7e3a94104845d1bc50ba6300804d000e4a1432080532486044c76782091ba200941748ecb0c7a4a8a174c6550df63b4a026c007250a044c02983af09fa18040268ecf1d963a4410486551ba23b4c1748f1f224e151444e8e29111605ec27c8ec7095219a2026c113250a0ebc27e8601000e1904029804d0caa197479f8ea50412091c29992a2809b180402692850c82044c3218ea51d5a121c12e88f51d2a22742a2888b1c4a1ff40bd84a91d4219a624992448c871804003928500a6044c1238dfb1e9a3d0c10486570a9e3d6c012890089fb112c3828da4875f044c1d784fd1b1a36246d682491bf513f6335844b250a19a400380532486044c026863d090e13f4300807f004a153c10486f71d9d18060038053020e040c76782091ba113f63fa916509f9153e6e88dfb1bd5121e00380531d523ab410482e91b910ebe3358007250a014c921865d090e18f41d78ea91d223acc10481070a66190c75086010efa3a521d7d2850cba001c31183af009a044c083854f2279188e335863f00a6009c2998209000238f43be86791ddd153e089924c8a6718fc02980250a9e19e43244487a50a197402992431b6a1df46c8835d0a65001e94286410c7e044c02985a90b3e078c34c8007090e1a2c6d28d8d0e06188c36c8d9509ae19846c4824915591b666c68da507e60fa4137865f1b121c6c6d682f904921b62345c77300a6010c2d4859f23221362243c4872509093e2bb85fa800f1a6412780068c93378c6f9877d1ba9093e942824f0982197c38d424fa50a1c1412744679da6091c756424f8c7e1e840f18a550e35001e00380710d324a1423384550c921c1424d824e8c931c2c3788ecb0caa3b4a243c4c10e09119e00380710d324a143358703049e116c24d424f8c7e044c02985a90b2e16949228bed098e39b48e88679108d04ce33c8526800f4a1412786610266121c249864100a6490c08980070e06188c31e867311b249d423381071d7e449c7484467800e1c0c9428053248604cc249824f0cc218f42338a60800f014c2339285049e19743308133090e124c00381131e0a3b2c7528f490e16091c6038bf90eb24cf231ec07107e60fd41f48e6d04c23a5a233c13309264b52127c133090e3a22099c0710d324a1402992430c7e044c1f983f507d20fbc0f1851d0a360d9c12784c108aa09bc32f871b0e0604cc74b8bec849f146c34c928502263a2432a865d0e4204cc31e8eda8267041c3858ab0800f1a6494280531192010c2d4859f0b2e078c12784c7017e031c28e851b222204cc003865d08cd001e1278053119216a42cb8699098e02fc099851b24860fbc28e83672222031c038928507e60fd41f486490cae1bbc38d80068c93010c2cf81e308cf19249ed4133a50a014c92184670a9a04cc92540078d163b2c75f8e911da63a5c003468b8f3e041c385868a8c934f740e9424f8aea49120bec24f0c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43821b8c3710ea60e6a1d9c211028a43621cdc1e522b643a4108814512b50dc64ab8753028a43a2105c61d090e108430b876306ca10940f2820b07360dbe1d9836f06e2438a1b7c37706de45421d9d17b06de43a21cdc019003e0582105c4870c3a108430b876306ca108c0f2839b0766192c1058978876707940f1897b0ea60ecc8b0823d2259192e181830712350e6e6d383ab11ee121c30b8423084a186c0098019003a03cc043867f09220e6a1b2c3ab090e07a40f1864b08660d92325c421139a1eec3a489ca8c9327343df89c68757121c21286490846256c4ac83ab12ba108400f801902c2192c18389168c971094210895f0752079421991510c2e438c8bc83770fce45ea324c649090e108c4d08421139a109400c801f02c20514260c9b10032007407984c1126919261d584870846192400f848708420064212816108460074079840b0c2e18743b1864b131e26d4492830701b20ef421990808c97079432580d90d3a0c1c3ce898a8d3b41fc844837720bd192e3cc818f124624743a988528c9326242108423134e26943cc818f084a006400f8161028a192441990d08c93108421189a707520cb41ff840b10e61f844a6843321c50eae985848708461084212840b0ef619246ee864b144227044b889cb135e1e64196818f054621f43e283ab108e1a74501464b8e72192a34ec3e907ce140c2ef82f28c93187421086170ec6192442488dd0d3a239a46ec7c31441192621284210846102c1f483e711ba192448487d1108d242647788e30bc22406286935091bb187430b87630c92237435088e780021ce44e187531369237639c89b8911b15dc9b84649944227044b889cb135e1e641ff818f0bba0cb43a9828b111a245492d87b8890f121c32488318fa21eec50b464991ba121c3cf863f94421f14508448791ce121c46e8013003a20c40e780c90c7e1a6448086490f7624d2324c6490c971eec4e1464983c62424058864b0c923712484c7bb12a524063cf89c112622544474c0b1025a36fa473c8dd0f3e239a243c487086a23741e188e911ba187430b876312121e7c4808a210ea6272a484c1e503c63b6c746823d1d65240646e81e5002600643dd89a1010a24d4189863c91ef0f2409a48e98f3e194e4c287bb130d09560f281e304aa3b2c73982431d2109560f281e304aa194c74148e7933e1eec4d048df83ca078c8128f650482406246ec1e703d221b41fb48d984923ea2450d10f04924512345c23b0d1522767dd824122a1226e07f8dc69117004c00c902290db004c00c801d032a0324024484b83ce07a47268e2307ed21264df87391435211e4dd873914211b163628e4c9087109490340458026079c0f1801d008a3932363c6c71c990c8618b8321133520c6009801f039e04ea40dc92f01b226b2405c1b103a11ffe3ac87368ffb1cd41a7408b8b7a022a3f8c013003a472471f80cc8f2724f405a89488f13004c00e80c909124a723bfc5c123c21ae48fd477d832a1e7c90344f780f613da3bdc98b0e72267a3bac7c713411cde196873685ef109c14a82fd032a0fdc19c833b1dfe0bda3b9cc0b1ec23d047c0810120051dc605a80b315f91dbe566875315311d9e3b38f9921d605e484f47678ece3e2c0b990b28ecf05bc0b68fcc8e5b029c55740e585fa4a54072470b802a003406547058bca11649684703880e08ca1d5c15107561d5c20b91f48da31b4415a46ff8f3e08e237dc6f919b21f1c68046f98de2073c67c46f7a14e20ca378c7c51a011bbe2eb8e1a8db302c48fe93c88573173c09b82b88b5311647a542f7852a0bdc90285a905851a4614a80bb01d24e121b9c45909b10dbe1b9836f22b50dc6874837121b11a2e00980190109013e96492d28073025c01c804e8ce7197490e868f24c519a6347865f0c3d199e08491e3034919962ef9138837f175c69185f4806b00d40df46638f421e7c95f463f800e18fc7398dd1055a3b3a13ac65b04ea3b6212ac00704aa0924737465384aa08f47524649869236fa323c95712b60c0c4ac463f800e191c31f8e868c8f0aa41538de68c8700c4405463f8556371231ec0071d2239cc1208d8c897b06bc293803d0c7612f42244625858e0b1404b922a8c47102405b89088c0f07b41594601877a0efc5e845a98c72144a2cfc01125b5165e3e287dd1a31153e28f88c48a8f108c90644f9883e181212cd25104b2094412a823d22bd096627c823f04b1151615682a7230d15060028e9f204114ce129823d04aa3ed2291c3f3000e0b0a27ed109222a091c7d244f9a2a2090c8bb44ef862607b480c44c181b20c1c82f4329880a0ca2256c00707e60b1224ac7ef0371121e1e4843488cf16d4217445d957613a427744558bea22b44684453828e43ba227c67f010d10be2fa921921890fd641885f487b704b40c24129883604a21d7d1ed1c350e6e37584da872710cc1fb43879c5610d2138c27105f50d1635c93be864b1aec3d742ef83da01e41898fa285d305141d49060859b206c1a5426f8d762662130c905035d08661e188ea815f0cb41d58757015d082e3a983b304224582104c33307860d9a0fac0d5036906fe13d820a82fb095411e916a829b45fc88b82ad205104ce211927e82271704045c5df0bf501fe199926a80af02cc7c84053870e4de2026c68f0d220bf2025c60b0c26) (ReplayFast.packedGroup 6 0x17fc176801305ae073c02240138bfe0bb418280130c36184406386c6802717fc18282ed0026007406584c51c990c163258304868f17fc17683470c7f20c431f4347803e03241a3892a8bff194c00f891a84b73ee412d916e8ab7444c2ad916d04823fca2adc25b04863eda05cc5ff01722014472436d8ae623ba182c36d13be1f3c4f142d785ae0c12127c5bd049d13f628185730ab50c861908926826b07940f184fd026a227240dc1ff133120262de93708fe3088c07782fa8faf1c7c347872086bb0d7417a47b78672048a3cec6330cb2124434247938a0a475a3bfc59308b2428c48288e10ab11df6317862d0f6915162a2902a8df31764766459d884e1be22abc59d0aad0af600382bc8c4716e4311423588a208d23bdc0d51ec11dd62de888c8ccb15cc33246fb8df62c7201ac63300691d860038d848eb7001c739470d87b2202237cd2951ea51b562f28ad4846b198411a469794aa1a5a1d3c3f9074d1b161da8ffc8d7f0ed435f469d832a37f2323c0071b1d18760038b608427105c10943b38fb21872164c7d907660b2471f861d8f8a301a243c33b0e650ece2d88dec8717140c2ba85a885d3179476842c98b661f14604423d860e0eca0f4c79f07ed04ee4d789ad0f7a26c209ac1e503c613f411e82531f5d03ce42581ba81931aec726401f8f3e04d442581350192078c00e813b0c8e10cc21184211c22192c362878901e601dc24380a526ce07a4164801f0f920c441d98974803f007c00c81610df225b41c582e9137d0b2621189b10f9226b209dc1350192079c0f1813b0d760b249df87888aaf168c2648556826b06ec009801d026a033471f861c81e7006400e81c301e51876064813a826b032409a864b131a04ee09d80768717206c4b643478fb21f1450e413b8276279c3e489de847f175c1a3420b88020e0209ac013003204d4042813503761874064820b0b9e08fa105c13503761874064820b035e08fe1c588df0da9082e09a81bb0c3a03240f281e30416076c0ec877d03861b5446f81f301ea3eb47d1823f0d391b564c0897d0f9a261a30eca0b063a0c4c4c8420b837603240ed81bb01923a4c3be40c980321704105877d0c3a47243f881af0396032421389110e190326105861d1c7e47240e587f10daa032234ec019026a4e9c34e470d826a4e9c3b946d5803e00640b087c7139a25d44d089fb028a0c5c05a9012809f1164027461d8982032610581cf0416231406487f10735032610585c10026079c00c81e3035e073c1618991019202144be807907820c4c9c58fba8417185c3c486d50c3a082c3ad89df12861dd481587610e1a22bc8174775816202cc4c8848913a51d8630881e703c640b43bb878d206a40bc9d182c305d91d6e3c4864a8c3b1e2432586d50f121d6c4e991c90716170430b861d111a050c4f38761139e275c3a884e720950e2e1c587928eb7170435c877f0e4b146c3da46d58982472421687890f3e21049038135085a004c00c81d1010a10ac21481c30fae0efc34ec3cf1c8d1946096900a8417079c0f1864b0586082a325c1e703c60b0c0dd4647832e1e7c42144c18f8e1f6c50e448789d613d44fc43b38dde03643f743ab87fa16e40d14255847607942a384231c9a212c948825483d307a40f18362871702c4059899686e3175c2bf42ed826a0bb2190c7db125d0bb60dd821d8766249a0a1c5df0ae617ea045c573011504ee3ef87cd143904d609a813b0286032410e81bb05da04e40e842ed86e21dd419083fb039604941d282ed1126205c3e38953071302c40cf421d843a050c0f481e30e920da21b8c7dd014d0876064821d0fa603221b6c7d30fb6286a1b2c6810505032609a8143027606ec1b289db0192158c2b5857113ae273c30b81e50c3a078c9f687630cc903260dd89c506ca276c4c88013003a0dc41c48961039603241b68942871304941d28145030a20748f68e8f13cd0dc60dd81e903c60da43a4830486db02c44e286170026006430e876313ce1d4c82790350aee412c0438f74828704ec09a81bb079504ee09a83c5028604ec0dd8991003200741b6840b08520e2c213896101e6279c4d480d901d60c1c1459089106e21943db82e486db06ec3be830593c61eec4f3413b837626dc4c8886d0026079c00f81e9003a03244a181d1027623a45754143826a0f1411d81430eea0c14009801f003a1f743e38a171386072c0648953027602c424343058376079c18286a50415050e0dd8143060a082c21383aa828706ec0e881430efa0b5e3e9821d8f8e28820a1c3a50032007420583890716109c3ba86db01e6224444991ed0286422416b80d906e1050e21383710032007421380f308160db40f287c7138625d40c78f8301b21304701907f02860a8c328821d0e4a2134459875a890f04b480443b38f8e24d21d5c1e503ce1b521cdc9df0f86279a09acda7111604d21b8c7c713610d963e289e686431f1c4e643198b9e06ba16bc7c712e9082e1058321123a0c64497420b924e277c18d899083770d941d584870846108421286170032007c30e8763037626844ba89b1041605840f2836f07920ecc4c3420b860e24d20ddc61d090e108430b876306ca0eac21184250816079400c801f04160f240b083710c8e17741cd897b0ea6051487082d505ae06ea1cdc1e503c61d4c0a290d7047a)) (q (ReplayFast.packedGroup 6 0x27fc281857113de158c03b81bb102627243af92d28187179c0f181c6817b02f4061801e87bb15bc07a40f98b92140c29a40f581f21f1407c842d07ba015c4ff80f5077a10da07ac05701ea1cb222ac569219e4cdc5a94437937a029c49640f580ae1b544b5892d014e26f407a8813139103d602b84b1125a1b544b5841f0bba063c3cc843b087203d422a88870c7e163c4518833027a05b407589ab20aa17944c18437177a27ba21bc4370ce2120a22ac0570b9206bc2818195007a1e24293863b0f5611542248a130f3e1f9425292d310131d7c06447ab80ae1bfc2628a1304721eac799478980ae146c16f874a81eb015c25885c9125a1b544b581950f1203d422a8a130f3e0b7c39f87450fca1294010875f08c6146c9d044b180ae1b544b58195024a202449680f5831e1e642ee863f106624cc21c843b110e20740c488a900ae1e2407a80fd096227da404c057024a1b544b585dd027226f48f789c90b9206543c4845514261e7c2f287e5094e04d40af8465100b153c881478980ae1bfc3a5c7bb14251cb63e389dc8dab015c108c7c704211b1e2a1856081f3015c07c8a188d2f15d496942df8632173c93e8e9a81f310b407c87dd0fb2288c4f48a1f118a072471f897713fa175c49b84eb0a4a0b7a2b4c5cf0a061d2409c85358aea149a07cc7d101f110b602b842d129d0b7e2d8843905be0c6222ac0570b6616dc4fb43dd88aa10b422a83dd0ad214d2283c50723ad15a60a3869687bb11541ee842d0ad21a5e0e487c512ed15a622a85358fba1f144f445078a0e0872216c7c512a90f7621b843b0ba614dc45e883b031e06dc1ee842d0b6216cc86889fd144638fc240c7d9143d115602b894f1432176402b843b086e1d443e3853513ba22f40e4883b09f225aa16fc0a508aa12c2108c1c913b906d610882de81f3286402bc057036a03e44f441b581f2022c3ba843b086e281c4f881cd12ee24dc2ed81470ad214dc45d88bd114e20ec41781b516a2139c27980d5136627f450f85e11da103e607c808b00ae1dd421d8437090227444ec89450bb2072c4b1841f028e15a43de8604890303e43a5841f0d8e03e4240808b0eea051c0db8835242e1a5c0e788048d8f03e404586c68903022c2ec85dd129607244b440f9831a015c39680f9108227542dd89e51c7e202207cc0f90e5a1dd40e688310ad61eec3a885d9087610dc29a88bb117a229c41d86d512e6246471f848112ca13cc3c448318ea210ec4f589670ace107c0a38694890313e44b740f98e5a022c02b89f313b203e40e6896881f3022c3ba89ed0f32177420f89290ae201ec07c8a051c7e1f0c50040f9831a10ec21b84390b76102444280f9114a1202396c18d0b7220c4396818d0b72073442048318ad620c2420c08b00ae1dd44e889d90ace20c63cc843b086e10e42ec875111711cb63cc808b0eea27b44b4872d1251209e9ca87fb06311cb627385dd0e5920263e189e08e5b16e439647898ae220ba396c43b08720634059872c8a2306ec90f44a189420082216c43b086e1e2202bc057085a1f1c4bb4057908220242fc8057032e127c2f087c70fa6288c3cf86b91061015e02b851089fb177c27e442d80ae10b4288c7c713f910b642085e1036210b48f085630116074428887d3104d21063ed87c7143d20c628b87b4900b252c2b489468f7b499c29b40579012158c3e38573140e015c402897680af1f1c3de87c70eea27c402b89368fe3103c3f8405789ce015a417c43700f61202413ca0512e620162ed869724ce3e0a3f8c3fd076e209c0c943a782960e9a3f7c5c10bf51ef60e589548f1318fc45b8536896f22b425b474b839a073c49c4057887238ec2dc80568e5b2224258458f831e10ec21c858f107606da07cc18f087610e42c7883b105e06e407c81a48dab176c34b88bd107613e2363c1cf12951a5e21d8437028e14da345c5e722050ee603c83b903111a0e3a587dd0e961f443e28d2c82fb05f4450461d85761872339c0a7154519a60538aca8ca7433c3a48dc086130a5419c82c506124812325c0b31c36036418887ee8c93064c73f87368c7f10e421d88848c7b1cfc09a830d0fe11896033890e8a8b38742a243918cae0e443f3461f8472230230dc6bd2409185e3968cb28c2318446a187d51a9118463e487bd1a8100e62f092588027004c01c45ff802619a22aac0130ce50bde00982f68983004c31244b98026155221fc0130d2d0e6e009843e868f004c43143218026441a186c013247d0c160098f7a85db004c36a42d780262952097c013025d09560098882843b004c6f441f780264a2a0f2c0131325078e00993dc8377004c9e9413b80264f4209ac013245103ce00992fe8193004c25c40218026187a00fc013004100669af87b08027004c00f84c08027007c1cd801f00321e7c009823b0c2e18440f281e301e610cc3418258803f006406481bb003e087200cc63f05ae073c00c404583ee091c129906880330b5c0dd801300320954022801302760c2c186892e80330b5c0dd80130476185c30881e503c60bb412c8019039e0114341401980260bb416b864b003208ec9cd8135086a10841d8864913950bb616b801303ca0bb431e843301e50bb6345801283cf170c9b8401d82e205ec7c94013868e17fc17681e703c6004c00f80c905860c840e787888027) (q (ReplayFast.packedGroup 6 0x190402b831d07f61b6c4488893112e47b442c881501524edc92482b303c20a3c20984951266434474780d501ae04fc26d87e900161964036884f11da1fd410f86d722de096c7dc804722d112565cf87ad1729104e6a887ad1a7d0c763e38c4c84070b640d080f503ae4efc35491c904060c3c18e86e517c21c7c1dbc677068d080e07a81d70342072c5c585e10b8217ec16c8d11239230b405a93bf0d52231469085dd083e093c06983470a3e341c65286e10632139c03d83bd1026436c3d5849519aa4e5463880d51f9a4f0c1e841d783ae080c3e38d6684071f6c0ebcd1d0f86348207ac6d50342080c07a834503ad03d610186d503421ae42e59323007a065c2f480f5068a4b0c18287b48407076c3e68d1b0daa07646a582d9014e33040d085e91ac6104c3ef8eab01e21b946248317016a0edc36d8897102a1eb469c820309ba129406488c48fbf06846b184131a960b640538cc1190e1f7c62480b5076e1b6c44988591e724eda421c4a501911f7e72a81a0860b127c39483048f9b1f743a5c7c51a411826060801e87f30ff41fc8b0c83df07bc0f886088d5f1b0435780208dab0b6403b874b0fbe1f346b3431d863a0c4c616430f8daa0c3a420cd670ea633ca187cc0f061e30b20d2c4010349103e209840e8c131fa4304405599161d4c02a443988722eb23cdcd510ea633a2314c629016a02cc57a4629987e02c459b44838faa01da0d0c2d90876120c0d0862910863594420879b191121263b2912e9083210c6b2830f060e0c2c68f8c4b17f6073435e8f7917561c8467a841b01b219fc0a28d3d03660ed47834629887621040d0879b0c51210e3e18d689083120c6b487c7090632240d0843b05b2347c4218bab01b235a40758837102a18a42df85e1039e2d0c420810900f6093c69e4841814a02c499186bd189518a6241886d1ad1068624181a11a3e1f1c6b441a18906353c16c862910862eac4248b43016616e40d08c891ad2220c62593c5062620945fd91ed20aa3a3c67a41a188360364183830b18962fec7bc8cf5028a06cc41988170342064c0928cc507920e1e0fd83868c53120c6a7843b05b2210c5d58841191235a44248b43016616e44418c4b019e4f14412882b23da20544998e8f0f5a035467a8d3d20aa2fec03c899509da35943728f650e3e1264314488390c621b63e18d6490c71b9438e884d8d561c7a424c1cf087521066b480eb106e20540e78b4301661eb43ba8d3c849b023c12648318f42495a02bc41308222eb2005c0570015182602b86088fd3015c3f444838fa6120a3cdc8631091120e21d88410f3621b44188483109a218e37288ef249e00e2429c6bd21a52136418843b09062124436484ba62a058a424c5e11095120e436843b1062073416c8849081216ec0c68797110e220c429888910c6299c058841b01b20a2c1838825011a47b41958483109a10841e388f8910f10ec424886d1062073416c888710a62224533882523da218c06c80eb060e41bc03d8d3e91131eec6264887839a0b6435e871d0e42195442988e3014a111428c8685104a3de48f6848291071af4390849311dd1a3603d868c90db20c421d884910da108c2f086e50e3e1c7431686ab0d9a0a748ef82f9049e01b2355c699005218b44338295244e151c35582730cb6361c01087a100a521b643687bb1aa121b616c8267016620948f681cd10a6120c20485bb1ef22134431c7bb1915213606c80eb109a2ff2429c7bb1759213603c830b0ccd120e2418cf71916105c57c484b8dca3b4438f8625007121263dd8b44908f0a2c18382b49087073421d40e5a3c6042a062c42b032e1af414a899d240a35f425680c503ca385407247ad80f61eb2420c43b039e1e6a418c7cf0f76359a0e2c1c5021520be39a93928f57106c06c868d0bba34823cdc7bb1a41103e2078c8a8f13105439b474b9a421f2468e472d8f8a35a236ac317189d15a69a290c4887715a421d8d628c7f05140df463b8626163e0f68fa28ad31f4429ac43b1ad112de06c841b00f20c2c34644b18dca151a241c0eb1d1e3192240c1fb23fe06a41c3443b8f8a1eec6b044398ea62dfa21bcb63060e2da2191cc25060e3192184c1f706110b3e41988350fc221fc16742d9958e1eec562843705b247243e18ac285b32b1c53982d90f8e2a8216ccac70f762b1421b921f23ba073434c87351492107c2ee87c3158638fc55b84391466101405b893b104a20ac41491ed121a217443a893305b229fc2bf8a9720aa086452e8de115150b6614593bb056a297416c8f7906461ee221cc1cf086f2b1c3e28ac087bb1e6c2bf43238ea62a5a07ac5e90f3e065c191849f0a41015e02b87c5086e10ec71f89fd262e03d402b85b508721a6435d83dc8877015c3e28480886f10dc3e88056886f015c3e28a22885b171c06487b487bb268c05b893b096e20aa02bc05701ea24b41ee85bb142628642dc89f71c7e1f0c50643dd80ae10e421d8a190f3203d40c6842d110e209407a8057014e0f72216c057143203d42e885dd0bb225ac4ff8503014e26f40c9812d105220841de84f713de15d422c92d322061d3c09e815d1392106432443dd832626f2108c459093e3c2a07ac3dd00ae28641ee8057129e03d4108896a81eb015c1ee874b00ae0f74496805707ba03d406989bd129e231439f93bf0ad6) (ReplayFast.packedGroup 6 0x16a613b92aa84bb1f14209424b8a5a16a2123d2050d620b120bec17d22364554121918a848b091c125825d048918462f586111a8a1efc6a344378f4210dc25648e5893600dc6e94241800a23947e6824122b9239612b912a91bf00dc83b48dd9b6e4b3246cc06500b60a1245dc295229a48120b1c4251ffe055419f816291731a8c0e948b3837a074a457c199247920fe41f82ca91531c2c9ca48878bca42a423182ed0b461f044438560914731b41ee8c5c8a6701e429942318aa64e948cd823127523a2a1fac5d707ea1bba299cbc90a6623647d048a198fe1efc63e4245848a3eca44ec49f0bca4b1c26c922f0b4a118c28b48978faa1f241888c968ecf06a43b3488da17a3f840b690f4849301e47df8fb304923f8a28bc6930dd5103e2f282ed0aae103c28b84d891170b0c33c82c70c720b0a444c831086d038e2d280e307ed221e93882849107389c010486d89ea13ac64148018182003c3b947f58fe21f3435d93bf228d1fc62f586828fbf0cb40968c448f9b1f743e287d91a551eae2f2843f05ae118c92c479b80624aaa36bc4591cc11b5633a8e788d8718cc34046b180764aa2322c03725c918f626484fa881f066493c40bf881e02fc00f42479f9a457412391728c53018c9184609a592158228bc46506bd128e0af8157003d125696080f8886f1b0c3588020881f103c00f44318ebe1d7494f40a382b6078c95280a2882713c42758d36881f4a94251440d852a10321fdc0c107f300cc18c43758a121cca1afc0bb0c110d7614a82c28647014c11681f709590c763e887d917690c3e5db87d517710bfe3e287d115a5087e3e287d11771058e95283f68133026456987d515a102663df87c9159d015e0d0814101e901561e490cc808f06842e7800b05b2073c02b8e3f2136058c04c8047081e087a023c00b00ae068402a886707923de404c8e3f039e011c17f82d88133058c0d080570016173c84d81cf05b2026412dc21f04b60c4c3e28c4c84b71f145fe41d780a620c40f282f88133068402b800b0b9e487435488c5213638fc0e78047032a1e7c7bc816500aa219c1e4825b00360d741788099019a00c40eb83750ade0c3c18e87c519ed0c763b28417028a43f40df85b10f35096e0058057034201542118f790b9e487435988c5032a1e7c18c811907ee0a6c31e4055808e0684005805702c63de40b285cf243a231484d8e3f032a1e7c16c843706460ed40a282b3003644c470082f120c203643b2805521d9087e5fb83131891058e0d080570016173c90e88c5213638fc0e7804705b2096c433821f0352436c00d835d02c60fec023800b0342015c71f85cf2136087c00d90db02c6231412d88670352073c0ca879f1ef20f241788099019a00c41fc81d6843f068402b800b043e096c43388c50b9e426c71f81cf05b20c64322835f063a06840058057118a096c433831906be087c71f81cf008e0b647bc82ff881e075a12dc1a100ae002c2e788c5213638fc0e7804705b2096c20981a921b6006c700816902c60fe45d38c8701b20bfa209c25b043e06840058057118a173c84d8e3f039e0b6418c864508260c76207831c8827029c207c4eb051f1f146a8425b8342015c00585cf243a1aa4462909b1c7e073c0ca879f1ef2103c00d913105e2096c2bc83470cfe0a3a207c1a1076f2314159c5250631096e7bc8765076e45d210fc1a10016015c46285cf243a426c71f81cf008e0b6410f81a921b6006c0b182b310ce0d7412d83fb82d20fe40538cc117ee31240f6921287f3146c2b7869e84b706840058057118a173c90e821f0566219c1ae80471c7e426c00d86a9039e06543cf8f7907920bc404c80cd00620dd412d81d686eb15e41a3867f060b089414142b3808e002c0d080571c7e173c84d821f0036436c0b181a9243a23140e7819522620acc0b4851b0d3e007485742ffa0ae417c0b68f7c85671e7c7bc82b305e310cc1e482f085671aa4182857901a60d1c33f82ff0cc21c7a10fc1a100ae002c2e788c5213638fc0e782d90632191410f886706be147c1598375063b33045fb8c49063a352a1bac7c5189a35442b7927a863b07b405a9018861f1f145d6421f8016073c02382d90566087c2ea87c5175a2ff425b8c8a860b45cc3c891828567002c0e7804705b23de415980a703ad0ace0d08319118a147c12d428f8dc21c7a12dc56f2305087e6b18bf7174e321c2ee84b684071bbc06c922c83af358c6608ba7102633c20a7c29506e9015e00581cf00ae03d63ec87c51acd02a6822918301ee424202bcd630f86357a023c1c90017068407a85c103ae472400586b9068a1ed40a785e1264645c4182400b8016074407a85e1034217040eb85fb23920b64023830f0dbe03c437284db0e3e1234036404781ea075c0d085c105b2002c02b80a9243a068407a81d705b24724005805704061a643ba83bf0c52011c07886e509b601b436f404787f2103c02384311002224c5818859276d080e06981a083c30b5c09fc6750e3d02a63e38d5080af17848e486291a2230b4592893b105620543d6824f1a0d011e61f8af51832303c2dc87f08017080c0d081d701ea472416c800b062e0c72005c20301ea075c0d091c9118a4efc35485e10b8217ec1df81cb0d320654376879f05b21dd41a385170a3e1b842538319014a436c06693950046)))) (q (q (ReplayFast.packedGroup 6 0x17943fa85eb1ef2037c02d827705321b8433f872103ee1e8428485ad066e1c040b0838a86e71f446ae43378bca15d43bf42bba4da4abc1614299899a07fc26682990186009214cc05b1e2e07243584277809e037c131c05b268d090e3e287d119a2340c5a78c97085e43141968415031a10042c4882c846b02cc096900c81bf013c3fa86e9099a17ac06f81ff886a43341f48a1481bf013c26980df04b2195413c81fb0cfe1baa06fc04f0dd213342f281ff04f2037c38b867d05ae12b41658509098616b206fc1ff04f219543fa804f1ef2134411d84d3054214a422e8681000a188448a862d0c5e029497d82c50f5e23841f5812301be047e18e8203038a246a06fc11f043a008c939883d24ea037c101c7d90fa201ec6a240df9faa037c7d941ff809e1fd47bc84d10dd2134c2f2828303fe080c39082d70866238415e872f27b5080e2a4808189a6179490488e127b501762568bbb0869013e3fa85eb0bca013c866805d11720f340408655252232343428459040613642e284a70e1600f400f40a98f8a3252040c05d010202a20abd06b210e090c83f40f9a2a6090c8c240a980ba17ac3fa804f219a1ba43b9870b03a610cc0ab8235025602a4370872103ee0afc6be40a98bd61fd486687730dd21c2c0ab81d3025610cc30e80a908b215d447240a988ba1504069830880bb17ac3fa804f219a017405480f90e2e09e401e92aa84c315340b1c56f1e0503e63fa8f79009e0174054870b0e4203e40b141fb853237c2054c05d0fea013c2f590cd0152195413c92c50caa01bc16240a981f21c2c7bc80a902c70b043cd40f98e16179437a8031094e0dcc04340a98b8a1c2c02a8f79219a1ba425680a903a610cc2a48163067e00ec71387c1050502a601885a8814715342b780a880df0a64375405d8fea013c2f590cd0ee6074c21980370145013e2f286e90fea17ac07c86e1009e07ec38b820300ba06a403784590cf64b2421f826304c24bc415d83371afa10cc3a1836684c71d7433c42619c160b141e683eb0e860da2037c5e50d0a18cc3178e0b20ea0f340ab88e708ca01bc1c793da80bb023c9cd849900ba35aa101c9150ee60b2c34286c30f3a126446d41fb83f61fd407c86e10dd21c840fb82bf04061084418420381f21c840fd87f50392013c101845904b23ac41c542598aea126a101c2bf0ff107ee02787730103023c2ba8262809f03e404080c1009e19fc33e8448830716cc2d887c51ab9013e07c8081009e01a61608720809f1fd40e480f901023de437085e50dd23a1439081f7057e1e8428480690306142406081fb002e021c2ba804e83f717941af8f2308ca1582034ce8507920a0c2a992350866005c03484ae83071cbc1c940818fea03e437480810e2e1dcc1658e75006902060e48e55043e175c7bc86e10d9e1c840fb86b70ee601c404081fb04ee10d41f1840b04061d3c13084eb0be609743db81af024a096441a88391042244c0c187b9028a33ba130c26101b2422c3c7909284c3175c3e288a284b31bbc2bf8c6281030b0c14b87730b5617240d78449010204d2101c7a106ea172450a81af0a3e155a07cc6e901f2195437587a3094a285207cc54925721fd42f285eb01f2098410193bf0b9e0b0428985ff0aaa1a741d9851704b11a76281867991ce158228bc3cd08661a72101c0f904c202943fa81c906120c744368202881f10c41d142618a924ae42f28261118a4efc2e783190bfe15544914261a5721fd4012883f058e0f9414c84350dd619e42318260823b245c18e40f98a924ae43fa85e50dd23de4904891d0182249401284ad01f207ec15d85030b92285408e86930a2e155c13b8575110d04762a492b90bca140c2e486930f82047414241ab87ea246a08ec5e5035610cc20783f701c618f43f1811d0ac103e601285490fea3de490492b90392179470582c507920a643a686eb0352118c8fb92c90ac203e479849259ef207242f2879f277e173c16085130bfe0a0c20792c90aea3cc42b0491d8bca1dcc2a48f7924124ae448e93bf0bfe0c6446289238a3e44e248ed2b9004a20fc1638277223121b6185886d122d071637780d90389246e3e887d91925080e184831d00f2245c101886c92331eec6ad49178bae1f643e884b719250c263ec87d1180908ae115830928020fda17bc13304560bda123c295048d220e09991eb017d1ba601480ab03bf1a640ef43838bca108c14a80e30b5a0e0c07784cd04aa220c2a343838bca489c09986e907064e042b04883867a220a184c33b045a0c22441d23320f61582061c79f01850e161c288828187171c3f240a39ffe055406184a70145245631690ac91bf126c31892768d87450c8a7907684c7237c6b5425f837a003c4708ee900c64a6c78b92af2299095e437845100ca027a128c86f1dca4f6a122c911048a097c361865b0d0a18cc002825704a23efa12fc25f04c63efa488d08b22e603ec7e646c3a30a3f8c07d909289eb13d427587c51ab509b613686c327b524265a381d2920b14243b144af87ee12bc2b046c3899e0a1432b86c291d300dc474808691f324cc63648f79aba082c66848eda5ca14943da48e980ba018488148e782be055a136c55304d91ede22c890482af1a8c0e9835f0352055c3db426d84da1b0e14286c304fd1e6e14191f724691ac613b879b0595) (ReplayFast.packedGroup 6 0x1a2421192270266220c330826b067a07ec01040258fea004c01280ef006603c407486e90bd601540e9886708460a543cf85cf118a07a40a781d301820d7c5ff8339079900ce009802501e21fd437488670bd63de41e481d3081a015414a842301c603c43cf85cf03d2150c1c140258fea004c09992270dce19841a380548027004c01285eb121200cc00987f5004a020435e87210cf61eac2848459010e12b40cb842504be124c7a54025810e00940098033010211048c84025802600cc040821108b20092040c033010e023c009848901021af49be86e10e42058c22886850c66150427893ac8103004c019808f0101021e00987050066023c0198013010e1af42f292d126aa1c8204fd08501fa3f02043c03300260206244830912360c2c24f85e5040636346c58eb680ab1f643e287d11ae100d635e85fc806700cc3fa80351ef207fa01ac0330fea004c2f5805526fa00d448440558066004c3fa8f790bd6015429687cb0e02003c2f2816b03a6031c05180070471015600980330fea17ac0cb8035047210dc2319310806b072445985e509a600d49ed865d086d00d624f85e502d63ada019c033002617ac48480330bd6004c0b581d30b9a22746e140338fea004c24f85e5032e10940e3815502b602fc13283f31d6d004e01a80330026020401a87f500aa086411885eb0066074c04380d5013e39540b1821f0306094427585d702c615bc25b85f5023e232c0a291ed11f1027e1d984f5023a4efc2e788c506c21502043c01301f2004c1d984f5023a4efc46286c10e820bb2040c08f1daa38ca02ac055006a17ac01981d30dd2004c2f28459010239540b18e331e1e1c7c38e809f23be1644744800f04ae168c33d805b00c6452c3638541086213ac128408180aa00d42f5803303a60ecc27a811d277e0204007914b0576018c1c54081802638cc02ac0350066004c2f280550102003c38f871d0c5a4bbc34282bb0cb2195c03193da8103003c047845d0d0e0ecc12b80df0e2a14ca02ac0350fea004c07c808f08ba0ecc26d824510de09241e640358bd600cc0e987f5006a0f2488c8480806b00d43fa8f7900660154296838a80ab00d40098e32806b00cc01a87f51ef203542f581d300aa395412e81830ade020201ac0330fea004c2f581d300aa395410f818304ba021c03885d71caa1c7c335827d006a10d41f282c3014a0714450856f0bea23444538484810f021c02a411f87ea41740df40878fea004c2f5803303a63de438f871d10021dcc33b81f701760b0415f84db08ca154c00f827f08660cf202ac7f51ef209742f5803303a61ba406f879f277e231402a852d001e1c043e585e5035a09b421982f1057a0afc05140558bd6004c01981d3010e0fec02a40df863a060c308856d0355021e2f587f500263de412e803303a61dcc052811f277e1b0416084db08c6154c1b240559d8a021a019c6e90fea004c2f38425086a00cc06f81bd00aa04ac12c821902464e9411a816304a213ac130425180f21f14677890b190904ae02a80df037a00cc3fa8425086a179c3748013011e0944095825d04c31c7435d86470a82058a095c0df037a179c02a80330fea109421a86e9002604ac38f871d0c5a09847408684846b016c9cd9073274e0b2c11a871e84b3109421a812b0e3e1c74863862d0cea098419b81f680ab1fd40e485eb00aa3de4019801311f609740a08b3d0ade090c14488fb0ff21c7211ac675093212440fb825914b5058e3e287d11811048e3cf832509fe1d1c3a083570cea35ca06fc0330026037c07cc71f0e3a136c316845908c61a12073c56f030e39f403c8bf081bf1fd421285e7038e00cc21a80130e3e136c33f827d0a9a09740b140a385864a94033806527b60a0c32b89150d0100ce3fa801309ea0724212812301463ffc076803320e6023c1d980df000a1b5c24c80f880671fd40e48123084a004c0518fff01ce1bd4076838b0fea17ac02a808700661f1427a87d9169a356c11a8cce814717ac45989f5094e1bd427a80a309b509863ae875f07090806482855c82471fd400984f5084a10d40e48201037a098406f83b30a82048c92142498a7e0922130c7f50026179c37485eb00aa0e2c92284f51ef215bc130829927b6133c14188f324150a6627a856f0532132c2a9854b01862cf41018243112e3e647f38fb31fd60b4c1bb8c68853339847f084cb0186080a130cfbf2306080c10ec5c70a361ec2100c4f50bce071c13084da824708041aa835b0246087213bc7d9176d09663b187e71aed037e2f282e710de36ca027c67d0041004e02787f50bd6037c009808f00b6021400781c911660e2a07cd08301f1004e06f86e9009e1fd4009827709a60a6412c842108a24a4433d84ad05ae097c3ae833786760e8a14cc85504b109de009804f03ff23841c54081843e175c1fa85f5119647b4499806f8afe31b2012c57511bd004e02786e9099a1fd42f581ff009e134c06f86e90bca1fd401286e1002602040fb806e810310843d0875d04be4f6a037d25f0e41004e02784d301be1ba42f284cd004a1b8400981f70f4214242d688e10a2a440a009c3cd0dc2134c2f287210d0a4bac30789150c6641d4904801327b5009602784d301be1ba42f287f50a920204037879f004a12b2037c43304be4f6c3af806f2579037e374804f099a)) (q (ReplayFast.packedGroup 6 0x6de3e281b683eb04fc03786e9002617ac19281d310ce4efc46286990d661aa418787c503ea0ca41afc3c906bb00fc1aac423019209bc371867705060bec17c833b80b64bb414d813506310ca605a84eb0bae16c42b785f501f2232c4ca91ed20a507d62f581d3277e1aa435988c510ce1e7c21180e79ef2075c1f583a50846175c064826f03ea1b8c3af83a3106a04f441086d501cd0c3e2f581d3277e1aa435988670f3e108c27585d7002616c43e2856f0bea232c8f6857f061e30a2192c13f09d6004c2d882f1064a1f140a78308864b13ac2eb85b11ef2058c4ca881511a215bc2fa42f18f8a0bc209fc5eb03b20174037832500de17ac17f81d3277e23143548e77027e0322192c5b10846175c2f582ff0f3e05ac0e98867277e1acc35487c50ade17d446591ed0afe2a6c187c1d707d607d2164c1ed000909de3e28a7a83eb108c1a3826f0dc61d7c1d182fb027a07d2137c0d3068e08b411283cc84db28b405a8aee827f1b8c09f422f845e0bea05fc007017d092e3e287dd172105560aa8b2a848b0f0430042438f8a09da11fc7c5067108f633f932c83c71f145a741c58b620cdc20b833a81d3219c2118295064a09bc35d80e9254e09e439040e98d761662068c1931276307a037c0d101d216c403740e98f8a3212037c0d101d2043400987c5150a15bc60984eb016a071458381c9277e2db434c85d701f217d44ca88cb179e47b47bc806e838b02d4275893b1056205c094c8ad119a0912091c0b506262654710860681531f64054410d8fa21f1464b40d181a216c4009812301d2078c18381c5039204342d787b10a0617c42f7857b0f8a2e9411e84b702520294164807100f60c647bc8d370a3e092c76441e38b621f1455f41c58b6216d40c1c7c5167d048e3e28c46821b060c068c7c5021a0cf43e28013021a311c1458abf060e090c074856f024608340e280d1167d048e145830707ea2e940e481c5167d043609180e90f8a090c086801304be06dc0f1823f0672072413b41e38516071698c81fe836f1f6462b412380ba043607487c5048609b40db80b5060e13ac0e293bf118a15bc34c80f9021a035409141c581d21f1412181b704da0c1c00980cf016a13ac81541b781d21f14121826d061e08342f681b7147603460ca81c9118a030c253838b01a2048a0dbc93b104a47b40db81e314a106de22c841b037206dc06a813d09b61edc2aa81c4861f03a43e2824304da0c3c51d93bf0d3203a40e48fb1032a15bc2fa88cd11560ca418c80a5096a127406143298a4a2312187c0b7127620ac40b88ad119a15bc122c5f50b0e0912136c01314f613ac2b783f516ce10940e480cf15fa0984815830b086a2f141e48c1f0326119c4158587115a09162e3907c84871f141b980130f8a03a42f582430132097c1aa830f06b60ca4136824503922d32194c28b065207fc3508d7086b731641228c5686ab08fc62c87d518ad090e07487c506aa004c17f82f1043e13ac183828b06b6090c0e482d2848702d4275819d080a24ec415881510ba1eb49e78111055e15bc9d6816300e207ac12183c924c90d6e35181c901aa23f416943558f8a004c17f823f05e10cf63ec8d5a8677175c19d84e9199e340409691ee8677175c0df8467028a328219cc7d916990cde3ec8d0086471f64667431d8f8a0dca188c93b016e47f2184c7d11a050bc63e88c5885cf1f4466842d38fa22d3a15fc18d105a4f120dac3b103690aee04e91df178502862e380c30066028214cc1b103a509b60e48b4e84d71e7c12c84a70b8e0654019846308ca04ae064812a84cb0ef41ed402589d600920f1c38b032e030c253844303c509863b88a3b016e29ea12fc3070622315a12ec04111d908362098e4883e7168c1064045808a07ca063c549018d09660ca8a1484af10043ef425188424a6a124c7a10f25080e20c8202848b1bb424140578026015a11ac48b26c908ae14a85a0841b165425e420382961ffa0ffc4050db1048e39f87450245047e3cf8197142a129c2f2815d0d4603b408f40a181420a7a0fdc13d0715077e096910c838b179430440e98b2e03a40d5c4eb1161056e09d87b0829f105c0a74155927630c20a7c56f0c7d04ae09a82de82470b5c17640e98bd603a445f411f8b9e1e7c281813500661b1c40482de81d3004c3ee80e90f8a037a074c7c501d104762b680f90f5903a600987cd0fba03a42cb85eb0fe215bc0ed80b5118a4efc34c80f9132a04443d68be700e2343c22c867f0a36126a07cc5b11022205445588d1096a161c2fa40e98f8a30c2071c8cd1e5a234206fceed18e900fe106803f00760c62018c03107f1031e95c85fe818300dc14140bf852a08aa040c02903be42c2009c0810282004c17f40a3846217944379313071a1582043c7c500490206009805d8fb21f1456840338f464a32012cad109d22afa009c013004a214c3fa80130dd2108c4338033004a0a54040805d079a0c8c3fa80130962009202ec423052a267402e81e5109902064188d7d079900ce3fa801310ce108c2f580250066074c25886d3052a09ac111835d13320d7c19e81f68067004c75580258fea004c43382950bd60094019808103a6370c063888a8103004c46e8033804a1fd4009886708460a542f58265006603c40e98dc3018e0d7400388af04a900ce1e4829504ca) (q (ReplayFast.packedGroup 6 0x5d47c3424b9eba2c9a091c4050621039e09681850246039c40e42478eee448a106c1ed16ad07d62d6855125a107a62ee858a807f173c994803e83c31f1c66541c5a66e1c920dfc62509b9060e1898e0f0c0d05563a081ba829f0cb420c8dce827302dc838893a8103373c4124019a3ba487c31a85c10f3e108c14a8867010207a400c81cf06ae1abc1868547048e089419f80110b8a22ea094c79f1086148200fc5ab026a463400f41238252064a068c0d10325039e2be87f2809b052c0a38b7c804b013401280e6809b0094026814f004a1f1402681230b6635740258d510aca15f42d78ba5028e05546778139197e17c42cb921d21363de46238bf50fd60b220aac4170eae1a52091c025009a053c01285970f8a0094091815501a632fa0aac7c5004a048c026804b1aa22e940a385cf2136311c3d887350aca174c1ff83bd015e33bc7bc8bf503da0554169820c829f07242cb4123804a0c72026c04d004a034c18e404d809a00942cb80250aca060c3e28cbf157e4314096882910421afc8f38cef1ef22fd208eca950162308a068c12d077a101a026c04b051e00963ee802501a21f32012c0250392012c0688123009a16c407a81b7047e174c49d8817119a17d4275805c809b012c068804d0246015c2e985b100ba13ac2fa88cd102e08fc0c980d3010f1f14191404d81a20152012c0d1023a021c3e280250096015402393bf118a18d436581230baa16c42fa88cb23da090c302893f0816106c06a804d0151021e0688055023a012c09185d50b62011c0a784eb010d053e3e6814f0bea232c8f682430f3e181449f857f0836035419b82f70151053e1218147083e06fa08ec0d10486012c0688123023a1f34025805509d203d409187c5169a051c0a780d30389053e2108219086a0c8c1d290c5025304b420341238aca03d208ec5d501ea090c2d881470bea06fc46683d3083e205c19c838100b903e633b871e81c70c0c8ed40df8dca1672068c3350096048c068812903924f2c0a7856f277e1acc34c88c50b9e06542d885eb0f8a22fc27580b50bea03e44668995115607d425a849d0bd21ca40dd82d70356037c08e80e308b6343a0d5c2250dbd04a602585d5066a03443e281ab04960cd40a7804b0e9615bc09180d10252034c6564129918a1cd49df86a90b6203240f084e30252343a0f0c3bd07fe051c2fa81bf02aa232c20d81ed23da31d40fa893f01aa09420d5c04b0246034c0258123008e15940d584eb0b6217542fa88d1102a233c410835f119621ec8f693bf0d6600fc35488c5019207847bc827706ee2de45b68373170d09de9df86a9118a0d5443341e18aca2d6c1fa8a77127e2f3c5ee80d510b506ae0258123008e15942ea88c50e6a16c419282771522051c1ff80af077a2a6c7bc8a6503da0d6c0aac5f5037e23341ec92e082534efc35486b303c22312068c04b066a048c2d887c50252174c2b280d102aa205c46681ab0be90346025812301a6174c2b282610b62034457e8a3b09d617d446588cd11a222d44558815132a2ba42e38f79243a2c8434c832881a315942e985b101a2205c46685f509d60d6e1698e76825316c46268b45016e24ec2b782d91056205c275812885a7171c90e87b10d661aa40f0c73f03c20322091c5eb05e21a0c19e856506b6174c0e4812283c7078c3df82d2824716c41ba812305a50dd62d887bf03c6048e49d8817119a048c2fa435b8bd61a0c178833d0baa087c0a385650b620d6c17f84eb016a17d40df88d1082e205418493cf1ef2058a1adc1470aca16c420f8374867b1f443964335866a05042d8804b0bd61a0c0d082ff0392174c2b284eb0bea232c466887b102e1f14169833d04320d6a19ac3350d764efc885433580960cd21bbc57f1bf2181219ac5d50b6217ac341821f0fa21cb42b283350fa2087c39681470aca0dda173c7c505cd0cd621182950dca0bf417f80d509d60cd42fa43778b62043420d8375824606fa1b9c14b0eae1e221b2c07922510ca625a814b065104e6199813916a6488c1e2865286c3052c0a38a4286bf265403c8b670782051c0c3435d829609ba1adc38104ce0f4c1ea86c51a050cf613388f6848f489c2a38247045a1aba194c7570a7101be3ab8b86809701bc025859684df01e41d8818680df01bc02580e78f8a0cf2037c06f00961f143e88d5d10ce09bc03787c500961f446ae88670f3e2afc3748013084617ac0e98ba5118a4efc35486b301ce11541ae83cc8097012c27580870652012a091c4eb05fd012e091801306b6065c02a80c30b8e129490e804b068d0d6e037812306b61f142f581db01e2004c34188bf029e15bc46293bf016a1a6435480f9132a07d412880c886b7048c0378359027a428c009842b039210d41d287c504de15bc17882d305fe4eb449d88ff1cf90ca6275812300de428c73b426f832e171c019826f0dbd0c3e1898606824717ac0ec8123048601bc09180130bd6087c0e98867277e231434c86b30d520c3c19284eb016a1f142b780f9132a0d7c5ad43258f8a2942187c7c516cd0a761e48866824717ac09181d884a31b8c94441f58fba2f9a0a7c7c50fba30c209fc5eb24720d6a091c1f500de04fc009812309d616c43e2814f066d048e7bc81b700aa1e7c275910b032a4efc46286990c6a1b2c14e82510f8a0c8c09187d9180d) (ReplayFast.packedGroup 6 0xa5404b870b0b8a4aa437a84c103fa3e9c3168282866b0a544bf920486470ef4073431d8b7202cc33342ff8f421e8c01042f185e22b8405a8ae485e302c40598bbe85d3132c27d42e7802636e216ecfbb22e6040c813425f81fa420212cc0131b550836009820c8487004c6178be3154508fe00987c71a85087e48880ff020e3dfa0ffc5cf00ef004c03b41f783ee1eec3e38be483ef30243e98be683c71f4c3e787bb1a5507860f087c30f8e34a20f0cd2d0fb635c20dbc5e10b5901de84d80768307004c334416380260782053c013014d04fe009867281c71d4419f40bf80263d62054c0130f762b32043c01300ed02161e38dcc80bb065402e4057852a109c41881e500ad017634886e500af0a542138831241a08b405f81f7058901561de84f6806b09640234025852a481485888888027004c01a8025010d00d6191801305ce009601a85eb06de00d4054823f030600d4054823f00ae015401285cb0f621cd424481b707fe1ecc02e88671ef20e9419b832d06e220cc439834f024a04fa02ec341006a01540128489015208fc01f8195036e01741d98079062607b47d18031010a016c37f80e0815300d402a80250b961ec439a805d218a038c41483b310ea095c7bc833680af00d402a802500ba02a402b823f02c6060e0e4824282c700d402a805d004a015c11f8489036e0c1c14583ff0f661a6437780d9083620cc41b883510b221cc432882105620ad417081ed014a083c1d98319024a175c01a8055004a172c3d88735091206dc1ff83bd0ade0d3c8f7818506560cdc09e8421078e0e62086c1ed061e0abc34c83df05ba1eba071c0350f66122434c81b70162060c9e44057806a1ecc244869904be06da01ac035063a015a04cc0b509dd012e05884ee806b012c2f58025006a38bc0ec404b80ae00d42e480e30342140c04c804a81c70bfc2948035084610d401285650dca1c7c21e85eb275a15e4278807b275e3f8204cc2e90dca434c24f871f0d321ad478580290972150a02bc025006a17ac71781d2806b00d41ad8024806b009471f803500ae043201acb470069015e1c2803500ae38fc7bc81c905e2087c04c8307031e106c37780d9065a20cc1518e030a5a05147274057806a072401a83850b9a38fc1788163043e0ffc183828b03da1bbc419885901c60cd415840359c7e0e140f1810d071a087c0cb80350342015c2f382f104be1a64124871c806b43144148821025a38fc2b28383077213c40b193ad0cfe00d439081ff05e10e362b486ee870b009471f82fe834b47940d243838aca174c233426d813a09b219bc3370f921bc21bbc4d50e4109762e3825d0a4d04e62028138838b171c0e240a187e2028219ec5e906790dd6276864a86e71c5c355436f8f9a38d2182c411060907a62eb81e886ab0d5462d41d7884e075a1afc5e50d8d0cf60cb8506864b1514002426d84da2c5a184c3bb03da0c4c4064305883e106c63a42d18d721c72137c0b714d508be1308abe80df1d4403741f58d3200a4179411d8a1a0bca04ec0b30239004e012856f03ea38fc2f58683013a07d471f834100260a7410c8163013208bc17f409d83ea38fc04e821e845f05141b8839704dd04fe2628318818b11c48d3409f975e027c781409d8682004c2f5809d03ea034c341829d0392159401282ff02c608640f180c501320bc409f835c842319dc18242018dc608ba02fc05f010907d60698054813b0274108834100260274717804a81eb230c38f409d804a03d402a8341002603c42e5879f0bce0d04009842b032e02748ac413f91fe4f2204ec49f03e90226100855880270c9410c801306aa0274192813f0836181441a8821106e21940a385650a52059406987650132106c2f582ff01b209bc0b183c901120bc4145830705c2083c1b7413f843e009471f82428027004c09f821186460cf209fc0f50027004c1af40998f8a0c22009c355013a02640258e3f00260d5420d85d7087a0bc417f93ad060e0364168413b860e4b2a04cc0130096106c2eb813b0132386c06c813f106e0a2c183886505ca1b3c108861105a313c4346413b809617ac0e985cd0836175c168805d243a23141838e1b01b21ab409d883710ca4b2c367849f08c63c2a1afc09d0486012c71f809d043d0d6e71f87f086af045c6c1435586aa02a204ec09d015202741aac0251c7e04321a2c0b30162305a04ec09d010e027419182e6867f1d5c54d41ff85160c1c0ff409d813a0c94012833f1c7e072411f433f8392078a192c3250fe10ca6124925885a3122471f81b6813b00943e2809c84bf0c1c168409d813a12243d98e3f0d3201740db825f05a1027617f85eb067e015c21d805505e20c1c0cb85eb0d0610941a284f1275a1c1410886dd0dc202741944345a79220ac40a80b10b6a23f408880d500f61c149d6433f8b6a174c2b2833f05e24f2440b88cd0bea13c421e93ac867f015429485e9032e1af419c41ff8d3207fa19cc249087a48bc92c86250e350cd60528ea6865335f41cd42498492111416b43258f9a0c8e71f8024863b0d1401242d1851607fa167c18f028a0b3c0d982d505a24d82188c32d082a0a8c80f42cd865a1054166430d893e484492a42f781aa1c32164d255088a1282147c07d1f4909de7f18d7b08e63f52020c041089108365b2820d16e9007634f801d213a))))) (q (q (q (ReplayFast.packedGroup 6 0x4344096840103be20cc41a8d59102e21cc41085c123ba48740cf87350162095c39f8c4319da1abc1de84f7103234cc6a6845f0ebe19921c6c3bd10310d8e3e38d5a86233bdc18842b38aa6039c52681cd0565039e07382b385662a92073c3630aa62b442ee838d05b2051c1de87510ad6073c0738a36871b022c2a943638aa608841b18acf0e9247721b1c7bb15a10b7e10c822085671f1c56842b18fb61f0c687429f8cda19bc5f44223987a13e461a421b8446086c56b81cd0875088e57887c715f9086e0d8821b14522b5c57a8147087615ac3ba8afd15e613e441a87bb10422bec73e80d3077a2bb210dc08b087508361068c550f76315a106c7c30f9e3162100c3fb0392110a0f4c405269a0ad20ccc4ed07ad031e24f85e12406031c26e418ba2e2238a0beca6326b2480a0b4c60b0d91055e13080b1167d04ce0cc84e104a9036e0a3814b1705026606d8da280930124a0083f100521a640c5400787de001c1b1405f839e173c90e86a900be0c645aa809880bf173c90e81250f621cd434c8e3f074a072402f844307ea116c203845507f2114407580b5060e1bda04cc4330b9e487434c8e3f0f3e07240ca83f70656017c22183f508b6101c22a83f908a2063c20f8799016a0ffc183937680bf173c90e86a91c7e1a643d881c9068e0f3421081cf0132017c70082b281331e7c0ca84e3097a120c2b28383031e107c0f683ff06060a2c3cc82b126d2215c19591ed07ee1814050804680bf0f340e7803f039201e402f80990ab218ec1aa409986163e8c7be80d90419017e0e78e3f0b9e1e7c0e4819500621a9c047805f20ee02640b4801500c219d41858319053e055c28f92bd01b205f42ae856b0a25026601880a702d200fc2e786a72322021c90e87b10d52032410084550ab20d5404c83e2825708ec05385cf03920e4c2458133025600c48c8805f00ee00fc1b781ed20d603641b88e37010d04ce18f830b06260e341b880e906dd04ae03c85cf00ee04aa02fc03100bd04ae245803f0b1e0dba06bc5b50bb61e7c01a84a703d2173c0ca80330bba0ea40a28417065a16c420380d7041e0de44408839036603641b88223044a04aa06bc5b50bba101c0ca879f03d208e42ed80350b9e00cc13585030ba20ea40a28417065a16c40e480d706b615d4969838b0b661d3c791837d0262220416f88390e7e03240d9920920f1035e1c484a70752051420b832d1e9e139c40e91ed10f606cc109837901aa036406b874f0eaa086c1b88561109e04cc96e889f06de033422b80b5207d16d61d481450b6215fc1ee88350e9e20842da8e7d017e1d4c281869706b516d63bb83dc8b67173c04380770cfe00fc14145b18392138c2b484bd070617742c5c58b07b916a618584508b4706740ed413f877e0ef409f84ae8b4318c42cec6370e411666269871e894310fc125c7bb080d0886250824b16ee08840e68ca8849704a41108ca882532a3c0948cce8027004c12545978026185a2c5c0130edd0b8e00982e28b13004c4074587802641922b7c013244115b60098a0e8ad3004c54c456580262a022acc0131821155e0098b6a8aab004c647455380262b222a8c0131aa915360098b488a97004c55c45498026319a2a3c013163515160098c9a8a83004c675453f8026338229cc01319ad14ce0098cfa8a5b004c67e45178026312228ac0131a71144e0098ba68a13004c5a045078026358a27fc013172d13f60098ade89eb004c5d044f180262e02275c01316e913a60098b8c89c7004c52544d98026349226ac0131a25133e0098d088987004c60d44c1802632ea25ec013151912c60098cc0895f004c65344a18026331a248c0131991122e0098cca8907004c53a44818026309a239c01318a1119e0098b6488cb004c620445d802630ba22dc01317a511560098bca88a3004c5e0444380262d5a220c01317ad10fe0098c008877004c57b443780262c9a218c013169510be0098b2e884f004c59c441380262c3a206c0131469101e0098c0287f7004c57343f980262fca1fac01314bd0fce0098bea87cb004c56543e3802632021edc01316090eee0098c728767004c6a943b180262ec21cdc0131a810e660098d268727004c5d9438d802635b21c4c0131aad0e160098d6e8707004c5664371802632421b7c01318a50d6e0098d42867f004c698433780262aba19ac013196508ae0098c7883fb004c61b41298026331c0fe8129106a20843ba8cb5045601ec2b88cc3066a051c2108187076a327219ac01303fa04a441a8821198e1dd465a807b0456330c0a39225030d08ae009808b198d04a60098cc7024a178427c90d11d1e330c09e816d02e232742b984fd22220e2c3af88e92582367c09441fd83fa2c4419a882523da08aa19ac2330336333465e8489183a09c620283888457004c66384f90116330a0fec013198e07f4110c7c7199d07f60e78ca8811302243708e6083c7078c58f87bb1641078e0f186fb0f862c820f1cb21106a078c0098b1b239238fc0e68b21145a033c56c841f0bba03ac0dc8aff01aa219c372877304e229f20f1c7c7162500ee01d873b03fa0cd202bc7d30f8e2d3a01dc22b012e00ec0ca81e30442206c02b41e39ef207860f181e083fb1b9439d403b8456025c14a81fd04420b1401d80ca84431a6435b802900ad07f639d822b0442) (ReplayFast.packedGroup 6 0x2054040845b00f20c4c08480d5011217a40e38edd1ec9020671f84c10b8e48743d886990d5203240d5808106aa0c1c0914115880a09dc71f819d045e0cb41d4812d022a067a074ce3f0ad2152c2d884bd081a0cb41d4812d080216e408a90e681af09dc428830101a603a406b85dd1c7e0be40a085c7243a1a6409585410a92151424080eb05160c1c05a83ff0da104ae0da83b502550be62b4858b097904ae2ee857f1072244c41a8821028a107c40987531e9e04aa0dac5dd0afe20d443f814510261d4c0da835481d3034c07481b103a600fc9df86a910ce108c71f83cd068e1b8c12882250cee0be419d828282571ee42cb86cf11f5035e0d881d30a5a0e0c053812b01ae122a180c3850a660f94053881309210bf63dc86cf0e3d058e0b184ae85ef0e0c06c837085db105c0c7808d05121caa13bc0870565077e170839a818b09dc1d980c507ae3f5a026c1df009a33a2172c3bd0782116a15dc0a1092106de2df849f036d0936019800a845f08bc2a580b7081908be05a80b1084d055e1508157045d07ee15081fb10d202c4596423b8c9a4c1a10acd170f7634620fdc09510d107be2de87e483872cac3dd8b28834f28e43dd8a3a823f03b468687bb1a1d03b63e987c71a91039615987db0f862aa2027c677009d030e11d824c80e715cc3328395220500ce0cb81ef0186129c039826b023e1e7c2e4803301ca069c22f85e7010e231484d83470e7e1d1437082ed01da03c415d81c3026a0fdc18c801b035907be03981c90d05039603981c9032e127c061868280e7069c22f807301ea1a8c0ae80d503f60e2c07281ef010d039620482150b2e130403d83810166139c0724215a5be20a4410821505c31eec1ad4215825a01520fdc1fb00e503d603981fb01ea01cc10a82bfa5be08e641488750e72095a10ac0730f7614b20fdc7bb086107be2f381970472092492c8463088a0bfa085c7bb06dd03d622f807301431eec2454073834e02842a6807301ea109a050c073034e02840858551029f0504043410b8142069c2f38197010e09249be40a180e6069c05080b10215028603981a70142042e239846501eb38fc04340a1834e028404381a708be38bc71f84910aaa0c1c7178405031a04b40cf88251056218442e81db084a38fc27083850aaa0a2c20e808d055e1cc40f68533087e1a8c0ae83c705ed0286202818d00e6069c22f8551098204b40cf8825105620a442e88750142076c1c48799021a0fe47bc8541065a0ea420c808d1b9e0a2c1f140a187121e6422f84c1034e0c5c18384d507c636dc4338541074a053a039c1a700e6021a04ac0b3016a086a039c45f00e612440a0808988be104c0d384c3080a02242a28db70d46076c1aa80d5060e0c747bc807908b5022622f8413034e130c49d88171126122c20c8089075a12ba044c42508be122c20c8413098624ec412887b080a1e643cf818d032e43341d28081011a0cac1fb80a10ea60c02040c28905161a941aa4073834e083c20083810b7220a4410821500e607ec25481a7019e10041c08829104220ac40a85b901660224815812d034e100404a835901e2076c43390a3027a0e940c0807b01f60d6c29f8dbb0832020204ac1a703b6109486683a5012a04f4459818100e21dca04ac1a71ffe0354085807b071607a2044c1a708020e044148821025a179c27380f503b6025408390cd074a06040c4813d0ac607a422c808883d307f4183822a81eb0d640ed88670dca03d436f4095834e10041c08829104204b40ed8425012a035407e8fff027a06040d2c3a5219902563cf84a9034e033c059845f032e1094804900111c2140c2e380a10c9e0d7a039c4a9034e0854067820f0b7202cc096840108be36dc35181db01aa01cc7bc834d009602540d2404b82721564025845482730c1c2d4409589ce0e0441288610b7202cc18e807908aa101c22883f3083a0a2c17281e908b21b3c34c8591243901ce2008381104a218441585b9016604b42b6855509c20e14239841d060e0a2c0f4813b063a23f415f813905c21a6c326807309560cc4197809503dd08560d3820f08020e044148821025a08540ae8141077a13dc1c5839a842b069c1078401070220a441085b9028207ee299838508320ea409684f70ea60e6c0fd8648841f085421b854d028212a40d3845f0362086c06780b5041e3de4100834d09dd083e0d3821b016a0ffc25480cf08621e642128547065a0ea420c84ed07b643341ac80f121461b9436f82fd027a10bc10788c30512139c1bc871910fa1a6445587e10b1a160c25a44ed88320cb41ff8799060e0a2c6e5931a834f069c05483e4834f22fc22f84bd09da103409684010b1238fc2a585b90282171c24187b1016e1cd40d3882910ea095c9c985691ef20fd2276c1c9117d13863cc87970709117e05383830f76034c1f244578f860aca21dc7db05650fc605384ae80ff0f1403f4081831a0ea41968081032506d60da845a87df3fcc3838fe287af0ecc2378fec876709dc062847908da3f62062c47d08f6031213bc2771af611fc23a919e86c70da419983ce83bf01340a28b9e8227077c069811283bf24646ac411386c634541d981df039a2e8c0a38d4d0ae60ecc1b18d1503be07345d181471a9a24640898d5883bf08846ad83631a2a0ecc0e681cf17460acc59d841f0bba)) (q (ReplayFast.packedGroup 6 0x3de439a939317d100fe01a883303e207fa01ac4a9102e24ec0c187bb04020a841078597066e0d043e380b5007e133c1de881302c600d418c889521b604dc17783f2826f06c42cb83ff066e2164150841f0f32063c1e39055045607a495780d905160a8c157834320b100d620f88171276060c3dd8201041e165c4098163077a049440c8515026e1e7c01a826b0bca129c2518804841f205c49d8183039e205c49d81830f76080406987c7054200fc439885919462a741ff8813016a058c15888c5277e342c39a873f0d321aa40dd8309108e2f7c6378251009e1fdc41393d884030e6c0ffc1cf023d07ee3dd839a83e3434409e84f9008e177c2b9826b220506360e7818281db07ec68780ed03e2060c0fd8d0f03fe0ff40c683ab033e34dc2448ab5016230f20c6c0d3197207fc1ad85c1077e20a440b887511262ad40c683d9051a1cd43d8418d831a0d6a0ffc12d01a632e20fdc1f1030634fc2b5835b03f632e40968401077a07fc5ce81471032099438183d9103e352443987fd23b907fe0e6835a83f70d6c0fd81cd173907ee55a81f1030634fc2b5835b028e07ec5f8808f078201e41b2881d103e47b440b8a7114ee24fc20583d302c603541c08333078634dc7ca806b240507ee0a385db053a31fc5a88833102e07ec0698d4883f70a7463f841b0792299c8868c3d024a0e1a0f8c35b03e2073c68741f183e21f4c6a441f19a7e0d6c0e58b9d08220efc7c191ed11222ad40c6c6db187a47240c641b58b26166a0d6ca2b012a2c2a0d5c345042d014e116913100a5068e0fd88d2831b1f6c6a34183966a060c3e18b30830706ac56d818d166a06b40b181a3085e060c59991c9043638fc7bc8a2f019e07ec571808f00f23d920d6c42f03062ccc8e4821b031a2cd420f8753076a3a3c0a28833106a38fc42c887f243e07ec1be869907be0f5415a418d966a060c599842f031a2c8c51781ad1662472410d830706262c045718f79053a058c4098b08835b1f0c59a41ab966a10bc0e681a38f8e2c8a0c6c7c71669060e3dd8b3482c7058c6698a930a7e060c6728ce7031a2c540e68b7b034630840d58ce31c7e337c067893b104a47b4075893318c20354372877b0e3e09d417d41ab8f86339a0d1c16319a614fc0c18ce519ce07345bd85dd031a2c5454991c90912338c66f801906ea31820c6c16319a6073c29f41838f76339a0b1c7c719cd05269078448827f021c19b412b85c2006a08cc5b1015103e607c8109086103e607c81158a5a04263dd87c3003503e605480a7010e1bb400d82bf014102a60e981db01523b8408483c301f2006a084c3e51dc2103425e81090dda006c1e383f5025a38fc2a585b90802068c41488750282171c241882f0f61042613b80f98f860e0a078c6ed0b1103763dd837081af00cc0d0403187f60c2c1ed401b803622fc06e801b01ae042401880f90b9e01dc08a83f1068214e41d484e908ba0f2c08c83bb01e2420208cc53907321d4c1a083cb07521e64019800b0eca052c1884115827e0764095811481f3006c0ed403181ba006c06b827703b607fc01883170f8e0dba018c0a7118a4efc27482590d52046407c803f0292093419683a907320a4c36780c91b7a0f2c1128030829312bc18b84c2827f029c0b1412b8066002c05f83a68213006c084412380a2235411d410983b200cc053810901fe04fc05f87650796466208cc539062e1202084c0a7021104563e3852c821302fc09f8765079645ea07cc2e7048503a604a822f08c900c613f82810062113a06ec01b09b21f1c1c2401b81ae006c29983b107ca09dc0c18491065a07242a68401025a06341c284e1083203742aa80e907c247a40cf819b014a02c42a8861b08e503a613b818309220f9406e92f50aa903761c2841909c20ea419681c90a9a1004096827701ba03a414480f9033e209443d8203006614d207cc473014a02cc163856f0aa103a6200832d09c20e1420c80dd08e606341f082cd23d207ac0cf819b014a398c2a840dd831a02c414591f0813b0c4c21f401b81a6006a040c4b304ad006e13b814101ae0204044801b09e207242a3408988ce072410d401b81ae0204046827701d238fc044801a811b13ac0e48412811308bc05a81c909e9006e040827701ae03a400d931903920ffc044830f108e08041ed85c7243a1ec435486b30e7e0d1c0f280f8811338fc0e4842710ae21ec0e4820f0862080c284401b87fe0ea413b80e91c7e1e7c27e8195277e231401f86990d52022400d81ad011a155c5aa828b060e211c1fb885708663ad475c8730811b13f49df8699032a38fc27a83ff065a1e7c21183f707260a2414d879908320334018809d10ae217c046888f0b1a160c25a84e705a613fa04ec4fd277e1aa434c830f040208441a3408989fa231439a93bf0d3206541ff83a9065a09dc3cf8319024a04641a7887110ee21e443d885d10460c3c10088470aae108c1fb839305121e6420c80550ea60adc04684ff0e6e0dec0f8867f029203746ef4081833a074c13b80e90102151471f8541041620a443a8821025a0274240819d019e00cc86e8735272611042e387450e7e48743b280bf03760b5c81a8055035623ec0f4408184ee03a471f808109861194105882510f600cc1b782030a2d020621282771c7e067406780e9045e0454260893b1056) (q (ReplayFast.packedGroup 6 0x2ec00f40a981520edc04d803d0f4a1bb400d84290ed23ffa04dc03d0f4a1bb400d81970f3e0c8404d88c50382148205ec7a50dda006c2148017001a056409740a98d721e94376801b015205640a980bd0a5502a63d286ed003610a47ff82b90f3e0cf2039c8bf0152086403940b58a7a161429d40a982120e0a039c8bf015204640e484e301e209dc7bc83f507061eec1f285cf21364efc35484bd090607b40398867032a231431a879f03ae0a6c14483ff0d32107c2ee80c910b6035407781b9004a20cc052901c80e7046405480f104ee3de41fa84bd07061eec1f285cf2136120c9a5856500be0c0c88f403f8016023c1474025826a06ba00cc1ed087d002e073800b1a1e039c005801919461eec230401980321cd4073800b099e1ce48ee8d0c8033002c07387bb1a1a1e7c26785bd0032065c2f180250a0616b4039803f194501ce28185730e92433c25d825c807f006401280e70016133c2b981970f7634343cf85bd0bc6140c2d6807302c62a7401f8183025a095c43c91e904e204da039c15d0d46132c345402581ce002c26785bd26e2002c0738d0701ce002c2b187bb1a1a00fc0c180d3194604b41de803f0306039c00587bb1a1a034c65184010ea2176454e84cf056204dc6858271104a20a448688750fda0d3c3ca83d90cd60bf200cc00b01ce1eec68684cf007e060c5c485dd004a158c2b98d07028e1d441918018804b039c0058b89029e341447784ce8033034c651400b816a0734012800b1c7e006422b8ab48017006407a8ab500162aaa00cc0b5004a477490f812b01ea00fc39f801909121abc07685df0ae6118c33291030ebe4b749678148803300fc0c180eb01ea02d4012921f0d320064086812b00e6305471f820b1865043620280b1278a211c2bd83af10ad01ce61c87c318790066012812b01ea00fc0c18073003204b40948cb8803303ac05a803f0306066c1388c77003230ca076c03f030603b420f800b195e34bc055c12d071901ce012812b01ea03ac01f81831c7e122408f80ed083e01cc09687c3196901ce01f818304e230541c68c34804b04ac07a80eb016a00fc0c1813b08024b7c0c9812d077a16042dc819f1a6a029409f82711876050c63e8423052a481405582c303d60af4195834b10e221e4176882302c6043401285df247601ca0a1c0eb007e060c09d92df032616e469a83bd025a03d405a841b10320db469e413f81d600fc0c1813b25be2aca09dc12b150e04ac01f818301d632dc28c80b1182a099c65780a5016a238c35e87cf196904ae10c80f502c6047c0b280d3034229dc0a888351042058c07687590eca1eec559856b076a0d7487683c917dd03d65ce80f50f762e6a07ac0f501a62dc207ac0eb007e060c2008193025a16e40cf8b9309122d7c0588a4481d702d4075812b039a2dc406980f4825703d406980f501d632e43e182211c7e04a60058cae81eb04a441291ed02561eec07a412b816a022c0764129839a02d2075c11f016a03b407581cd025220948f684f90f8634ea094c7c31731043605a803f030634f42b58265028e043208fc08b016903ae05a85bd028603ac3dd80ec81d703ac05a803f030610044148875104216f408f91dd0e6a3de41de812d06a64dc471f80b52392477401f85630a3e06240d180cf201a4024129810714b1047e05a882523da073407acd49173602d42de84f901e904360e68b9a81d703ac0b180b5105221d4410803f030616f409682570d7e1cd48ee80f5828634f2075c03f030608e40b140b5807e03d419a835b016a209408691ed10f6058c747820301d502d619b803f030603d419a8401027e4b7c05a410d827e043417081410735043619b80f5066a07f40868f7907e5043601f8183016220a443a882b10ba04b4200831327260c3c08687a7073503d609f86ed043204aa075c51501ea13fa05ac381073638fc19f403f816a073c19b8087007e38fc0ef40b581ce343c07384cf007e23bc0e58b89153a107c05a8c6f01b203ac41b8865023e1b3c09d8136823f072c24f85e10b9a0dfc28e81ae816b039c267803f032a02d40db879f023d02d607384cf007e23bc0e58b89016a1b943e18d0a816b169428085dd0ac6127c2f085cd032a00e426e844b09f603540238933028e1ef201fc03f039602d40738d0f1a0a002c5c440b5839e00fe170833701ce133c0948277067e0e6c00d85cf1caa3de40fe80b5007d04a609486ed027d04a60e782b081cf1f1c076808b047d00d60c5932302fa247a005c00b0bba00d42de814f031e034c07387c3025206340f48183041620948f693710ae6088a0f4c035039e053a0c6c4a90032472463d8e1b1066205c0c64129982a472409440e7831e00d40058a6f23921f0c073418f831e1eec559418f829e00d4005818f03d21eec61d886318f907a62de85dd083e386c4198835102e21fc3dd9371039e15cc0c181a104160e0465b83d504321b140b1418f8f861eec6a2418d841606320a7c035001604de3e387c3023e30ac8e48d0a806b002c0fe81fb029e0cda005c4a90bba00d4419800b066e1f1c70d80b5099e08ac0fd85c7007e4154084403f8b2e0d0419b82a107e64d2c18981ed09de436c9cd9212801700d4419800b011613e40d0400b807e060c49d882910ea00d441980d3030613e474781630116002c65891dd025a) (ReplayFast.packedGroup 6 0x6ec3c540e98c62482a055cabf01562a243dd80d3157902ae074807301d6291c0e78a31025a2afc20f838d015503ae03981cd01d32a7c3e38abe819301cc04680ab81160b62046c13914da023453480d314f21eec53d408d80e607f420080730156073451f4089882e137a02cc26f1459015652980b7144d012e3dd843e806705140dc880680630aac7b1401fa4ce02d200cc05903bd004e126801f0b1200640ed845f039201cc01880e9019e00cc2fe8073002615e403d81d5201e03ac7b640318b12076c08f40198b12007c0e4803100e603d422f88c9003e0b940e4803100e606c404680130802012c71f801901c204a496f882910ea1ce41a9404b8362117c00f8073039200c402580e9019e0154064808883b7117c00f81c9006201cc0d8869903b609341038589042e171c71f87b10e6a012a10bc2e50032038410b81290b76100496f835110560f7c085885d01620ada00cc0f1011a1eec00c8472849b007c0e4803100e603d42c441db803e07241e390cc803f076c0398087003e1a0a123c7a50d05090e2bb851d0a362482078c36f080e07b4245401381e2004a0d6c1ad0382044a11fc59f24e108ee1568f6484731f3c159422f82260704159422d86c60f42115cf8d03263e22086c7c7177102ae0a385db0ad602ac09683bd021a0c8c1ec881f0eda35d2112cfef033646a20b7c16f1081088e8cc8fd30336465210fd1bb2342411c87c421b838202ea105c3c504f60daa078c12d01e106960d2807b030d004e00980f903a600c610f81b11ef20fec03980a7043600c410581410b11082e03980e9019e0222018c3fb063e00c41058eab04ed086e21885891c7e086a10fc43104371eec2a6420580521c243838ec082531bb400d854d087e03d4094408980e6023403c8f65255a4b5c102900909de0222085c10b08e5085e22d8313098503260e4820b01d20324025421199ba1eec66d420f8b423c9a0a6c14d1f31082e10d831307f505fe2458739070905560aa816282eb178496893b3252505be3ab87511a01055e3b9807281c3038488d824702ae3e8c070911b02f642940ba911d0f0e05ba0bac1571f46038488d817f222a05d4864820b07224482105c0e10f06446a0abc15701c2125c306416f8a4a44820abc0e12236055c88b818f0009055e00280e122361d6c738817d054a4472079c68f01e50386070911d0a361e0489040e182ae3e8c24c816f006e15cc83680e082df055c7d184990af21d6c738861e82af00140ab91170926066a0abd2e92192082c03092e921921234107862f02ae44540b787fb2149083e8908e7b0eda448a105cfa302da147485242039fea47040cd91ae8403167c531884a83ff15ac1b241fd839e086a044c12d01110236078808c821304241c941fb8cbe3cf20f8c507072628241b841dfa672077a079c65d01e505c614f817117f107ae0ad82b283d305c40ad8b5883bf11ac47a400b890a002a0e0c4e7001506e62b8800a835b13cc005407580ea002a0d5c47b001506962b3800a834711dc005419f88ea002a0cdc4710015064e237800a831f11b4005418d889a002a0c4c47f0015060e23e800a82fb11e400541718ce2002a0adc66d00150526130814880a3014411d40d781ae056a0b1d1dd08bd057620a82ce82b31f1c3e98d5c82af09f49b940418c6201020a9d21d0341054614a842307ed01ee03d800a829f087c488825f1f75053607f8f7681530b740548e068293055c623414385d211a209fc1ab035904ee32a85c10efa17dc2bb86810e2e1ed4216850f0d2504e63e38a7a826f146c4624135911a04d40b8817b1f3104d685e909f02ea3e2a097c4e5001504ae1de822081af170422f404b81e204b40ce80e9019e012c09580d705d5012e0788401025a0674074819f105221d4067939306de1eec025847281af04ac078819d01d2033c1de903b03a6147c02580d7207104ae0ce80cf01d203c409683c708a20fe4311804b087d03260788401025a067c414882100aa1e0c1dc405581e2012c39c843e8097029c078812d077a3de407a834d0802067c414882100aa002c43a86ed0b8e48743d886a90e6a03241a986750a4a40248088139009604ac313822d03121dac803412b8ad61e343bb902f20a21d7c12d4129862611ca07ac19d025203d40e94129833a074c35e811e81bb03742aa411f832e00cc2f48338821b15ac13240f581ea1aec34c80f1023e01e47bc83f9021a4acc21f411f81ea1aec078812d0252439c4148821023e062406bc56b01ad03d6078812d0252439c414882101ea047c0c4856b006605040d041298b5e16ec2dc909b0aa1047e0ce81a481eb3de403c8197084203c4200812d014e067417283f90b72082c414887501ea0a5c086835303d60b2c08cc03d0195043639c8141087d03d6256839d058903c62d180a701e213ac21280f50922021c3768e3f003613047bc85b908b60b9403c80330bd212c42b58141098610149e2831310520c7441080d51bea061a07ac0a7014103c60ce829881df0c1c83740ed849248ba075d2b50ff5038e07182d8817b02f48bd40e7829a039c80d82a92081039e15382ab226903160c9812d1de102f681e8105233102ee05d8ad30f8e2a9a05dc7bb0fa62aa2054c107020240da03ec07d0015026e24d80c50015007e3d286ed003602f41db809b0152)))) (q (q (ReplayFast.packedGroup 6 0x46940158fdf00f601d403e816d02f243cc11188c323021c4c8b180771e2a3c4c8c0802d211e06f401b90cb023a033428d850d26a200040b284872086009c1648655236900de066859e805b46048b191a5006e00f40219043226e024c159802d0c06000438b91b4806f46048b182d51e2a3c4c865811d0a3614349a880010f5e46dc82187a7055603249028a82805701dc28e90bb1e2a3c4c28d8037118246048db906d0952240408e8713211e410c00080ff01260aac01587a7017105760ae81b902be46ac0c991bc82bf146c0ae815f03261e048e5415f82ba146c3c091b682bb46c40ae8ff70336470a0aec15d1e923d1c0dc91cf0c8a01dc08e415d806e41b484c91c300021c1c8c7872101fe0aca0abc15721960566006808b121d055e0ab88c102b2067c0c78fea82b33f7c0bd80412175055e0ab88c11fe1055e8d5819b2379053e0d181931f15050e0a18b18829b029c02f40258caa00920a1c14b028a2b7209dcb850f762e1a09cc5a10891019e0338142826b01ec0f541018caa00e2075c0eb026a41240808fe8826b041c0828f7281d740cc8c481031f8d004e075801282631444009412f8486004a094c175002500d601a8012823f04ec009411b836a004a08ac1ef0025043e0db80128217062c00940c7818e004a084c7ef002500e601c801281f7480c00940f9849e004a045c08b002503c63ba801281bf247c00940dd91de004a06cc5df002503362b98012817f15dc00940af8bc2004a053c5bd002502962f180128147072c00940a1839a004a04fc5fb002502762fc80128113170c00940878b82004a03cc5bf002501de2fb801280e7157c6d2406997221eec5c7405fa6e2004a02ec1471f31012e0f38012808b06b408f80aa8077073c00940258c621a0200ec5a11bb5006e487800d2195005e6eb82d6802701cc012801303a6006c0538025002e0074022803b01e2012c0228025002e042c0538025003a00ec00b81ed057500ee00d80a7008a021c070820706ed007600d8045004a074c00b801d013a11ca00ec01b003a0c4c125401d804a005c022810a803700947bc803b0212045404386ed00361e9401d802501f201dc0d085e5014e0284201805f003a06541968079028a02bc3a7881d0302061c09285630b92140c969852703e6198c290403b804a004e009803a808b00940348f7900d2004c043802503a6005c053805d01ba161c5a3801d05ca027c1858045076212441c2855101b2177409484b7014a07042e481af024a0c9c1c6813d0716011a022c0a70142021c01280690026074c00b80a700ba037404f830b0112161c5a3801d02d61eec1c4839305ee05fc022804703e2051c1cb81fe808b16dc02e85c90b56140c05180450d32046c481890723da20540d9810f027a0e2c0e04045895a1c8438e87e525de129c266804509460e2c047409f804a01a4009809f03a5022601288eb00d3029c04386ed00361e94044805f079a01a40e980a100ee100c0238115065a02fc06e82310212021c376801b0f2e092c0ae8de4817f00940538089079a219a044c0870dda006c01280a700d2074c050801d0112042401280870dda006c05380690142074c5a38115065a1d3c03b80470806007402f8145015e20740c08187024a158c2e485ab0a06149c96991b2815f05143d28797004a0b6c06e842305d9022608a80798212021c10983dd1102177441c8823011200cc11e82f680ef021c376801b014e028402f8529017e0424134811480d3009401dc1c901f100960ec80870dda004c123801a803b00747bc80cc803b073c00e8079002e06840e480a7004a110c22d80af088100960e781c9003a0094171816500f601a407d8101020e162433f9063202a00ec39040698392073c00e802502ca0b8c03d85890cfe439439080fd0206417c809803b898a36ba012c0cd039e007422f807b039200ec1e382e302ca00942c480710cfe0a0c03b8101020e01a480a4077a1ca040c39082f52025009600e81c9078e05940e782e304e6009403b90e501fa1c7c268905e80ef03ec083906309a21c7a01dc03b0199017e1de83b50a8900ee0e7845f003a01ec0388017039201dc376843d0cfe0a14098813502f204e401d80df025e235c02f413980360ef40504135850e053c05488d905824cfc957413180e205cc171814f015200ec11392ae825f04c40d481910ee5037e06f90e5213a040c0d4901281bf01c408081070ece4052066c1cf00f2027e00b84a080ef073c2c4401d803a15d403d401d802e073c03c84a11ef2073c03b81cf00f6029c00b81c9013e00748fc850b092a4b4a04fc07b039218a41c5401d80e204d4083801c80ef01c40ab809f035205ec02fc05f01f603f4857405fa0b6041c82b4025839e021a00bc195277e01dc0e785cf0f6218d43cf87a5025e108421a8589014e3de402f81d707d61aa400b802502be47ac207402580ee073c05385890f4a04bc7bc93bf084210d402f81950b9e1ec431a879f03ae0a6c71f8fc90049014e0a68f92802f01dc0e780a70b121e940978f79084210d402f8017032a4efc2e787b10c6a1e7c3d2812f084210d42c481d705360fac3548e3f03921cfc012834703ca0334029871f0b3e4e441d14017802e003406f412f8b121bb400d40778b9e073c03b4129a45a24ca08fc12f045d03d60ac821481d7) (q (ReplayFast.packedGroup 6 0x64c0cd8da3021e02bc2d684a50063491414182870e3e168409c92970dca00343cd838f2155009e225809b0a3a009c286800700623f8c78e8f1b021e49140b68287050600fc0b381388063112c04d851b0f020262001c003064a066c01882a9047500c601880e080cb06540cb8063807a074202dc06b01b500f604b803b0232131424f80a1007602bc085803d01560dfc050803b021600f405592af00ca018c02d84d3095a02a41f680dd00e218c424986550a36009492f808b1ef2212416b407181ba02bc3908071011623c2038c0a107ce0fb42d3856107460814035816f1cba35fc0388e58815302bc087803d007602a408d40ab826612b412a81510242043a03ac8c70595003e00780e50225018689287130e1e3f8a007c0f10116039c07a800f0e3e01849228283050e02ac1e384d080c3003c3228720801f230407a80a101ce18c400d80ab027201d4007871d00c20dcc8ab40ab8156083c3b9401b80da491409c801b0181039e05780a7000e027a072c7c30f9e357206dc76502de3e7a06cc18507b212fa064c5b90189030e05081648173051c0a5813a80e301c47cf80bf030502de30c8346815b1c7c2d093590cbe0bfc006810f0891026610180990346064c7f440999fba060c8d14093a55204a2047c0af065101f63e9810c80ef055498b405580aa066c0c18f0480ab36940c98d94807f00fc02a4073893e02bc0df803880d7036c67981451751015602a8f96807f00fc878818321dd01567cd81931f31009e0138055216e066c85f4061815e135a02ac027029e060c85a40439c7e426c0674029866601b40358d82800f02fc047800700ee028402180550052033403d8073088e00f42cf804500fa01847cc4073817e023c00380770086015403d803b0a36024c04c80730153143405385ad12024eca049c0bf011e010c02a807b0a3603ac3c0807d9fc63f0c0828f6e805302fc39085a10e3e1a6499b80290ee601d4124844880eb1b9400740558086001c050851b21ba02fc047868726aa18c492f86130caa1c7499b877300aa111c00783730d99015601c90ca8087001c0508077019a146c86e81a10a3a02fc04785630086015403a86870c62497c9b786550e3a1a6499b80290126167c865811d26fa01f2049cf9d0eda3e7a03ac5630a36147400380cd21ba0684050804300aa02fc047807501263e6c38f81ea8127010c00380a1017e023c066859f0126368c6cc81770326364a03ac5630a36147400380cd21ba0684050804300aa01dc28680bf011e029c03a859f03f6024c6c98da303263662049c04300ee033428d90dd0342143405f808f012607ac1598fe31b4a0fbc179804481271c8409c93370d7a047403ec08d0ec236341538d7880eb36046bf8f991f3616b40c984c91f2d015601d90dd06c2051c1048a3d1482289452783c10b760312021c51b21ba02fc03e8314807f066c0d190f6800f146c05f808f007e001c06981c524020f4412280a901c9001e02180cd017e001c92183d1048a023c0fb80550185001e01f851d0a1a146c03a83cf000e0d9c1f6810e80eb00fc021851d0a360ccc1b481e10522232201fc51d0a3602fc922822d008602fc047812f048a00fc0229197026a3f3201fc0bf011e04bc12292450086033428e851b007e1ebc02a80bf011e01d201fc08f048a491499b803f00ea0156036805500fa07da02acfcd1f96064c7e7403f811e050418c8055018601f401f806d004e3f447b38349027d01560498a57144e02ac02a8650812701ec1788f668087147428d80bf011e029c31886850cb6010c922822d0f6201d607a81f701760704120406182e2051c0f4402d80c200b2021c445017e1a149aa8100806f1c8438f869900520922016c09126b21c7a004c0610c7a4d62001c04300f6000c021819b033e46ec066851b006e14748608f2100121ebc03b807502da43e429590cb0b3e028405d4003800600dc02191a10356089428e90b91e1218c4004807700ea45fc8d0904102061c4c159871d0caa1a1404982790059024e16580e7019101d601e89012195010e7f2804300063f6c0c782251b52002403a850d00ee4d4203ac52b0087000c01b8fdb1fca063c112851d1f1e49148658fab004600f4053851b019a3dc40a98ffb031a18ac1a487af008604147e240438156010c0d38051807602ea021c1dd024e02dc05687e9108a07e201bc003006e3f6c7f281931fe500de01b8183033646b201bd1bf03464682017ca510f76293a016c179232500ae10d80f480070024001802f0056000c016802f9e7e18c425c402d815e00b40018009005e0454004801b014e46fc2d681ab0a1a4732017d245005a000c26584c9006e01b400d91bf0ab606ac8e6851b0a3a452484b91d322da4754861805123e600ba01bc595006d00b60018ff30c6200b40ac8448806f0364066809e805b36a4004802b821e143406e4003800600ac7f7817d1fc900ae0668da90cd60024015806d1f6e36a400492450a3a3eac2ad8f8f014e146c28680af0a863fec2d68f85005e132441e81231ff1000e0c1807d006e0334036802d248a1474053851b0a1a43040b681830312112c0048f2122ce00148e3821f0a8600bc32f9095107a471446a8002805b00240164037830606248dd402d9e4200ae286810e804f08ac7c54001837246ac0ae851d2176) (ReplayFast.packedGroup 6 0x2842e2870b02c2003c454807b03823e6404580b903410036011808b0006003400a8773001e0704016917d207e03dc84640158012022c0508015002f038c00240158012004e7bc80e6801b02bc00480a7013e158c011808b0342000c01d80a101aa0124131800d005e176c0a3893f106a485c37c80b50a6e28ec071857d01a2004a004c0150e42002435c87d7029a039c28d864500610026004886b011e002400b808b000602ec007807b0382376c7ea40178b3a0056004886b0086010417f8029002a005c04580030012003c05d807b03823f5200ac14d10d6047c01380150e39005e00b8009029a21ac010811f09b50086045800300120084435808f017600fc01588a9001e02cc81f40178082010c17f800910d600a400b4027823e0b4200bc0af0082010c17f814d013a21ac00a871d099a009a00ac08b000600240108015007e02ec007802b016601ec81f88a91fa9005602080470375003603d8fd51f7a04147b44009829a02740048043097221ac02080670042022c4878091002a003402680bb009e032c3b94009815e053404e802103a221ac073871f0e42197c2699047038e0fa4214842b00124cbc7518283050a18e400b83ca809f02bc076404d808e04c2025c0af026e0422004c48f0011011e30a80b6808719f407340418cee039a011c0af043a0422010c04b0046010402580cd0006011c010803b01460134021823f00563f52021c02b08a6010a026c0410096033402380210076028c02690470056010c1d0805c809b039c33b865f0e3d01263128598808302bc02580cd032a0924039871e804302bc0448021013d008e0e28022804304dc03d805080370ef41c6856b028e0f4c06c401180361f0c06781490021006e0678113012a004605f807b008a19147b540058eca006c008803b02860b640d08005028a33dc3e185dd083e01ac0a08e3f008209b4612804d209640d444d893a800b000400287350076050c16c81a116fe2eb43e1806b01ce38fc020804d017a16e41e4808116e500463b2801b0076052c0a3856b06c22e1c56c87c3000202e403580e7028238fc0208011009a02f482590350b720f2408380c516dd006e3b281651cd639a487480490036043c16c850d0ad643f200dc1650eca43a473490fb0036440438882b30e3e1b843eb85a1004203c428280ad02b9012687d810501fe012200dc76502ca43ec073801b008a01540278083012243a401d81050126405a00dc67f0006006c8794055856605943b2871321d1013e7cf80fd02060126833803d202d010e03e80688083021c021403f80ae070a013c0270b5900a601c810f004a009e28282d6803f0784043805f043a078200cc0190f9e2f64110829d18d1006664f8bdb053a31aa009c2191521000604580010026078400c80d30255006600987c30031004e00083c1076a0ef400982df0f863de437980d317a9004e0098d0104421eec0698cfe80271f0c3e78ca101a6340a000c78f0f0a1e4400080130ef20e943b28041004e0f041df83bd0f7607dc68f8cab009200a401f801e8053029421480f9000600a48d3851b235d01261998aa71a3e4e4433f800300f6007c2148ebd00523f743fd820a803f2e3c0a3801f09f101060008765074a23aa009d31721ba03cc9c8871e80031e3c3bc8791000201043c28012808305041d280a11c7e0ed401d8435019e1084061804105b22a5402c8361202d0106136904b209e414480b9035009a3dd424c81c0800300041d288eb076a068405087910f0a1de43c780c30276051c87e9101220a02fc28f8003214243cc0bc80911f3d00061de83b5077e0f043c887790f1e0e9401381f704221eec5538cab008201ec000867702ba08d47fb4001800600041cf92531e7a10a411f8fde8003000c0368000808319fc05f91ce802738fc020804902ae001c33b80b70a36004a024c67f0cea01dc1224041a39e146c8ec4027811600661df83b519ba0ef4656833307822f9c1d28d21003222f441d80490dfa31d401381e102c61d04020804e804f034c69680270175013e5048b9080930efc1da8cdd077a32b41e08be70f221de406981e11a5a012405d4019877e0ed41de8cad07821e443c287790f1e006406981e0808310a41ab82368033348466e833317ce0e9402086fd18ea00640b981471722028c214823716563ffc6c180d5022e08a455486190e4e035c8998d2d01de30c200ccd2117ce02d4001867f220243fc393936d022e190400c90de8083348409e80408093348409e8027008302d401fc0f10005009e45b88bd102e20ec0138b2b01462e44302893f060a035444c40278466299c092807f1861008e2a78318803b044c06482208023051c0a5836116ba02c456c400380060074001844b001702bc13192d08007112c013800300f202bc92c849f25a21c5c26380650491000e0138631219600340a680070cee0bfc024850d014e146c00280af000616b2002d0dd0341000e24e80270c623c9c003851b0ac6432c0118011248a010433584a5009e1c8c00180eb0ee613340c8871d007e01ec1508141001e070400580051f323e2c6cb8d9b114a0d2439e85310a5e1ea44424003804e001c252804f0c623c9c28d9245000600fc77d87330282001c3b28f79017500fe86e91568007000c165808c804f112c04d80070a1a146c053802700aa))) (q (ReplayFast.packedGroup 4 0xcc00682190031000e01b819d02b61f0c3e7814900064c5c0048d5c800706e4067804100064132008c0f1002200b200ec043003900b6011819d248a00b4454804e805b00dc0dc80451fc2146c7f4876d0f023fac0188fe2804b06744054011833a06c40e88025001e022c07380631ef203ec06f80050c860044023400f804a0374045800e804b02fc06e400f843a003a010c03b0142018c07d864301be004601b802500c1003e295850d001e00840168039277a037a007c52300a100260148405001e00ba001c0030022002200cc00300310076001801c80a302bc0fa404f800601d200fc003003d0136001805a804b000c012404580060112024c1a50011011e001816e8087000c09540418006200a01bc07b001100c600180e8805f0664004402d800605a2015c003018d00a6001820c804f000c0f0402180060c3200dc9950011005e0598008802b0444004400f86360022006c3070011002e00181128013000c22b800d00162b4c0508a51007628ec004808b05b1003655480030875002e0018238801343740698735152204b400d4003815e03e4045800d000600b400540038012039c7bc80af0012003401181a1000602840b28017017201ec0298f970c4a00da006c0090142039c7bc800d0116005a006c0230012039c01d800d1ef2) (q (ReplayFast.packedGroup 2 0x51c0048003007e00040038049103a20848f68a771ef2078a004c03b0096009a001c011033a06c407881d1000601e40ce81b101ba022c01a8009000e00dc0078a6300424e5401e804d010a00aa004c201001d000e012803703720114001800b003a034c1a08017006e00a449d882b1052205441080150036) (ReplayFast.packedGroup 1 0xf80a10006022c00040038026007a000c005000201bc21c400181e2008c0a6808b0342)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36895 : (runProg 6 (evenMask 217) (s36895,get4 s36895 0) p36895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h94 h98 h103 h104 h106 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z6889 u88 88),(R u1 Z3 1)⟩,⟨Z926,Z4679,Z926,Z926⟩,⟨(R u29 Z1506 29),Z5410,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),(R Z6122 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z177,Z3578,(R Z7107 u88 88),Z177⟩,⟨(R Z1037 u88 88),(R Z4821 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1840 u34 34),Z5554,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2675 u124 124),Z6378,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z365,Z3868,Z7386,Z365⟩,⟨Z1200,Z5105,Z1200,Z1200⟩,⟨Z2083,(R Z5704 u127 127),Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z6576,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4294,(R Z7658 u88 88),(R (R u12 Z586 12) u16 16)⟩,⟨Z1385,Z5253,Z1385,Z1385⟩,⟨(R u45 Z2300 45),Z5968,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6740 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3434,Z6953,(R (R u65 Z34 65) u97 97)⟩,⟨Z967,(R Z4730 u127 127),Z967,Z967⟩,⟨(R u93 Z1580 93),Z5444,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3651,Z7186,(R u65 Z239 65)⟩,⟨Z1095,(R Z4853 u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z5597 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6424,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),(R Z3994 u72 72),(R Z7509 u88 88),(R u65 Z452 65)⟩,⟨Z1221,(R Z5137 u127 127),Z1221,Z1221⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z5742 u127 127),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6612 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4366 u127 127),(R Z7771 u104 104),(R Z693 u16 16)⟩,⟨Z1411,Z5280,Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6004,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6793,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3491,Z7004,(R u98 (R u65 Z70 65) 98)⟩,⟨Z992,(R Z4771 u72 72),Z992,Z992⟩,⟨(R u98 Z1751 98),Z5476,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2575,Z6220,Z2575,Z2575⟩⟩,⟨⟨Z290,Z3735,(R Z7267 u104 104),Z290⟩,⟨Z1140,(R Z4889 u72 72),Z1140,Z1140⟩,⟨(R u98 Z1967 98),Z5638,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2778,(R (R Z6462 u88 88) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z515 12),Z4138,(R Z7543 u104 104),(R u12 Z515 12)⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨Z2218,Z5781,Z2218,Z2218⟩,⟨Z2979,Z6658,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z757 80),Z4462,(R Z7805 u104 104),(R u80 Z757 80)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5322,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2358 109),Z6038,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3268 64),(R Z6822 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7057,(R u65 Z118 65)⟩,⟨Z1008,(R Z4795 u72 72),Z1008,Z1008⟩,⟨Z1800,Z5522,Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6274,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3800,Z7330,(R Z325 u39 39)⟩,⟨Z1169,Z5073,Z1169,Z1169⟩,⟨(R u103 Z2029 103),Z5667,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2819 103),(R Z6502 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4210,Z7586,(R Z559 u76 76)⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),Z6713,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4539,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1483 29),Z5367,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6078,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3317,(R Z6856 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R Z6905 u88 88),(R u1 Z8 1)⟩,⟨Z932,Z4693,Z932,Z932⟩,⟨(R u29 Z1510 29),(R Z5417 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3594,(R Z7116 u88 88),(R Z190 u72 72)⟩,⟨Z1042,(R Z4829 u72 72),Z1042,Z1042⟩,⟨(R u98 Z1847 98),Z5575,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2680 u124 124),Z6386,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z374 u16 16),Z3878,Z7490,(R Z374 u16 16)⟩,⟨Z1205,Z5117,Z1205,Z1205⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2855 64),Z6584,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4314,(R (R Z7664 u88 88) u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨Z1392,Z5258,Z1392,Z1392⟩,⟨(R u45 Z2304 45),Z5980,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3067 60),Z6755,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z6973 u88 88),(R u1 Z38 1)⟩,⟨Z971,(R Z4753 u72 72),Z971,Z971⟩,⟨(R u93 Z1591 93),(R Z5453 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6188 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z250,Z3671,(R Z7207 u104 104),Z250⟩,⟨Z1108,(R (R Z4858 u72 72) u127 127),Z1108,Z1108⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2762,Z6432,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z462 12),(R Z4027 u72 72),Z7515,(R u12 Z462 12)⟩,⟨Z1227,Z5146,Z1227,Z1227⟩,⟨Z2189,Z5748,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R Z6620 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4378,Z7777,(R u80 Z708 80)⟩,⟨(R u12 Z1416 12),Z5299,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3170 64),Z6800,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R Z7013 u104 104),(R u1 Z90 1)⟩,⟨Z996,(R Z4778 u72 72),Z996,Z996⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5494,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2579 49),Z6242,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z7308 u88 88),(R Z294 u72 72)⟩,⟨(R Z1146 u94 94),(R Z4894 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2015 103),Z5645,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2782,(R Z6470 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z520 12),Z4154,Z7552,(R u12 Z520 12)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2222,(R Z5788 u127 127),Z2222,Z2222⟩,⟨(R u106 Z2991 106),Z6668,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z806 80),Z4495,(R Z7810 u104 104),(R u80 Z806 80)⟩,⟨Z1450,Z5330,Z1450,Z1450⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6052,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u64 Z3272 64),(R Z6827 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,Z7082,(R u65 Z128 65)⟩,⟨Z1015,(R Z4800 u72 72),Z1015,Z1015⟩,⟨(R Z1815 u97 97),Z5528,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2626,Z6286,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z342 103),Z3821,(R Z7341 u88 88),(R u103 Z342 103)⟩,⟨Z1186,(R Z5087 u127 127),Z1186,Z1186⟩,⟨Z2044,Z5674,Z2044,Z2044⟩,⟨(R u103 Z2832 103),Z6510,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4231,(R Z7608 u104 104),(R Z563 u76 76)⟩,⟨(R Z1358 u94 94),Z5229,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u12 Z2251 12),(R Z5862 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6722,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4551 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),Z5376,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6086,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,(R Z6860 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,Z6911,(R u65 Z21 65)⟩,⟨Z941,Z4702,Z941,Z941⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6146,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3614,(R Z7145 u104 104),Z194⟩,⟨(R u29 Z1056 29),(R (R Z4837 u72 72) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,(R Z5580 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6404 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3883,Z7495,(R Z379 u16 16)⟩,⟨Z1211,Z5123,Z1211,Z1211⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5719,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z2859,Z6592,Z2859,Z2859⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4326,(R Z7680 u88 88),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1396,(R Z5267 u127 127),Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z5988,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6766,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R Z6978 u88 88),(R u65 Z62 65)⟩,⟨Z983,(R Z4759 u72 72),Z983,Z983⟩,⟨(R Z1627 u16 16),(R Z5463 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6200,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z261,Z3689,(R Z7231 u88 88),Z261⟩,⟨Z1117,(R Z4864 u72 72),Z1117,Z1117⟩,⟨(R Z1946 u34 34),Z5611,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2770,Z6442,Z2770,Z2770⟩⟩,⟨⟨(R u106 Z492 106),(R Z4042 u72 72),Z7532,(R u106 Z492 106)⟩,⟨(R u29 Z1261 29),Z5153,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2207,Z5756,Z2207,Z2207⟩,⟨(R u113 Z2939 113),Z6634,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,(R Z4418 u127 127),Z7785,Z724⟩,⟨(R u12 Z1421 12),Z5305,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2331 45),Z6020,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6809,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7025,(R u1 Z100 1)⟩,⟨Z1000,(R (R Z4783 u72 72) u127 127),Z1000,Z1000⟩,⟨(R Z1787 u39 39),Z5501,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6248 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,Z3761,Z7313,Z298⟩,⟨Z1151,(R (R Z4900 u72 72) u127 127),Z1151,Z1151⟩,⟨(R u103 Z2021 103),(R Z5652 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,(R Z6478 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z531,Z4182,(R Z7567 u88 88),Z531⟩,⟨Z1332,Z5193,Z1332,Z1332⟩,⟨Z2230,(R Z5806 u127 127),Z2230,Z2230⟩,⟨(R u60 Z3005 60),Z6680,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4515,Z7825,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5341,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2382,(R Z6056 u88 88),Z2382,Z2382⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6836,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3563,(R Z7087 u104 104),Z141⟩,⟨Z1023,(R Z4804 u72 72),Z1023,Z1023⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R u60 Z2648 60),(R Z6354 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3830,Z7364,(R u103 Z346 103)⟩,⟨Z1192,Z5091,Z1192,Z1192⟩,⟨Z2048,Z5693,Z2048,Z2048⟩,⟨Z2843,Z6518,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z569 12),Z4246,Z7625,(R u12 Z569 12)⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5871 u127 127),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3055 60),Z6726,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z901,(R Z4587 u127 127),Z901,Z901⟩,⟨(R u93 Z1496 93),(R Z5381 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2449 64),Z6094,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3337,Z6867,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R Z6947 u88 88),(R u65 Z26 65)⟩,⟨Z958,(R Z4707 u127 127),Z958,Z958⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7161,(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R Z4844 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,Z5592,Z1864,Z1864⟩,⟨Z2734,Z6416,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z3983 u72 72),(R (R Z7504 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1216,Z5132,Z1216,Z1216⟩,⟨(R u106 Z2175 106),(R Z5724 u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6604 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R Z7710 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,Z5273,Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R Z5998 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6771 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z6985,(R u65 Z66 65)⟩,⟨Z988,(R Z4766 u72 72),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5469,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6212,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3719,Z7260,Z270⟩,⟨Z1121,(R Z4871 u72 72),Z1121,Z1121⟩,⟨(R Z1950 u34 34),(R Z5616 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2774,(R Z6451 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u106 Z504 106),Z4123,(R Z7539 u104 104),(R u106 Z504 106)⟩,⟨(R u93 Z1292 93),Z5160,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z5774,Z2212,Z2212⟩,⟨(R u60 Z2959 60),Z6646,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4434,(R Z7797 u104 104),(R Z748 u16 16)⟩,⟨(R u12 Z1427 12),(R Z5312 u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2338 45),Z6030,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z6814,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7042,(R u1 Z104 1)⟩,⟨Z1004,(R Z4789 u72 72),Z1004,Z1004⟩,⟨(R u103 Z1796 103),(R Z5508 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R Z6262 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3793,(R Z7320 u88 88),Z308⟩,⟨Z1158,Z5061,Z1158,Z1158⟩,⟨(R (R u103 Z2025 103) u104 104),Z5659,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2811 u39 39),(R Z6486 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z555,Z4194,(R Z7575 u88 88),Z555⟩,⟨Z1343,Z5204,Z1343,Z1343⟩,⟨Z2237,Z5812,Z2237,Z2237⟩,⟨Z3018,Z6694,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4531,Z7840,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1473 29),Z5359,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6068,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6850,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3569,Z7091,(R u12 Z158 12)⟩,⟨Z1030,(R Z4811 u72 72),Z1030,Z1030⟩,⟨Z1835,Z5546,Z1835,Z1835⟩,⟨Z2664,Z6368,Z2664,Z2664⟩⟩,⟨⟨Z357,Z3855,(R Z7372 u104 104),Z357⟩,⟨(R Z1196 u88 88),Z5098,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2053 u39 39),Z5698,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2847,Z6528,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z579 12),Z4254,(R Z7640 u88 88),(R u12 Z579 12)⟩,⟨Z1381,(R Z5246 u127 127),Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u124 124),Z5956,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6734,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z908,Z4606,Z908,Z908⟩,⟨(R u29 Z1501 29),Z5404,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),Z6114,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3353,Z6874,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z6893 u104 104),(R u1 Z4 1)⟩,⟨Z927,Z4686,Z927,Z927⟩,⟨(R u29 Z1507 29),(R Z5411 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z6123 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3589,(R (R Z7110 u88 88) u104 104),Z183⟩,⟨(R Z1038 u88 88),(R Z4824 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1842 u34 34),Z5555,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R Z2676 u124 124),Z6380,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z366,Z3873,Z7390,Z366⟩,⟨Z1202,Z5109,Z1202,Z1202⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5707 u127 127),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2852,Z6578,Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4295,(R (R Z7660 u88 88) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨Z1388,Z5254,Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z5974,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6741,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z6957,Z35⟩,⟨Z968,(R Z4731 u127 127),Z968,Z968⟩,⟨(R u93 Z1581 93),Z5445,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6182,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3652,Z7202,Z244⟩,⟨Z1096,(R Z4854 u72 72),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5598,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6426,Z2757,Z2757⟩⟩,⟨⟨Z455,(R Z3998 u72 72),(R Z7510 u88 88),Z455⟩,⟨Z1223,Z5138,Z1223,Z1223⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5743,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2893,(R Z6614 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R Z4367 u127 127),(R Z7773 u104 104),(R Z694 u16 16)⟩,⟨Z1412,Z5281,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6794 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3493,Z7007,(R u98 (R u65 Z71 65) 98)⟩,⟨Z993,(R Z4772 u72 72),Z993,Z993⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5477,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u49 Z2576 49),Z6224,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z3737,Z7278,Z291⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4890 u72 72),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u98 Z1968 98),Z5639,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2779,(R (R Z6464 u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z517 12),Z4146,(R Z7544 u104 104),(R u12 Z517 12)⟩,⟨Z1315,Z5181,Z1315,Z1315⟩,⟨Z2219,(R Z5782 u127 127),Z2219,Z2219⟩,⟨(R u106 Z2982 106),Z6660,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4466 u127 127),(R Z7806 u104 104),(R u80 Z758 80)⟩,⟨Z1440,Z5323,Z1440,Z1440⟩,⟨(R u109 Z2359 109),Z6046,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z6823 u88 88),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R Z7060 u104 104),(R u65 Z125 65)⟩,⟨Z1009,(R Z4797 u72 72),Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z5523,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6278,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3813,(R Z7332 u88 88),(R Z326 u39 39)⟩,⟨Z1170,Z5078,Z1170,Z1170⟩,⟨Z2041,Z5668,Z2041,Z2041⟩,⟨Z2820,(R Z6504 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R Z560 u76 76),Z4211,Z7603,(R Z560 u76 76)⟩,⟨(R Z1354 u94 94),Z5216,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,⟨(R (R Z3047 u124 124) u127 127),Z6717,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6080,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3318,(R Z6857 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z6906,(R u1 Z18 1)⟩,⟨Z933,Z4694,Z933,Z933⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6138 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3595,(R Z7120 u104 104),(R Z191 u76 76)⟩,⟨(R u29 Z1044 29),(R Z4832 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1848 98),(R Z5576 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),Z3879,Z7492,(R Z375 u16 16)⟩,⟨Z1207,Z5118,Z1207,Z1207⟩,⟨(R u109 Z2122 109),Z5713,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,Z6586,Z2856,Z2856⟩⟩,⟨⟨Z618,Z4318,(R Z7667 u88 88),Z618⟩,⟨Z1393,Z5262,Z1393,Z1393⟩,⟨(R u45 Z2306 45),(R Z5982 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3068 60),(R Z6756 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R (R Z6974 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z979,(R Z4755 u72 72),Z979,Z979⟩,⟨(R u93 Z1593 93),Z5454,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6190,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z3672,Z7209,Z255⟩,⟨Z1111,(R Z4859 u72 72),Z1111,Z1111⟩,⟨Z1927,Z5606,Z1927,Z1927⟩,⟨Z2764,Z6434,Z2764,Z2764⟩⟩,⟨⟨Z465,(R Z4030 u72 72),Z7516,Z465⟩,⟨Z1254,(R Z5147 u127 127),Z1254,Z1254⟩,⟨Z2197,(R Z5749 u127 127),Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z6624 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4403,Z7780,(R u80 Z712 80)⟩,⟨(R u60 Z1417 60),Z5301,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3172 64),Z6801,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7014 u104 104),(R u1 Z91 1)⟩,⟨Z997,(R Z4779 u72 72),Z997,Z997⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6244,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,Z7309,(R Z295 u72 72)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4896 u72 72),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 Z2016 103),(R Z5646 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,(R Z6472 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z522 12),Z4167,Z7555,(R u12 Z522 12)⟩,⟨Z1328,(R Z5186 u127 127),Z1328,Z1328⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨(R u106 Z2992 106),Z6674,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z807 80),Z4506,(R Z7815 u104 104),(R u80 Z807 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5335,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2363 109),(R Z6053 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3273 64),Z6830,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R Z7083 u88 88),(R u65 Z129 65)⟩,⟨Z1017,(R Z4801 u72 72),Z1017,Z1017⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨Z2628,Z6288,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3823,(R Z7345 u104 104),Z343⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨Z2045,Z5675,Z2045,Z2045⟩,⟨(R Z2835 u127 127),Z6512,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z564,Z4235,Z7612,Z564⟩,⟨(R Z1359 u94 94),Z5230,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5864,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3051 u127 127),(R Z6723 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z883,Z4555,Z883,Z883⟩,⟨(R u93 Z1493 93),Z5377,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3327,(R Z6861 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,(R Z6920 u88 88),(R u65 Z22 65)⟩,⟨Z953,Z4703,Z953,Z953⟩,⟨(R u29 Z1557 29),(R Z5430 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R Z7146 u104 104),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R Z4839 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u98 Z1858 98),Z5582,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2719 113),Z6406,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z7496,(R u1 Z408 1)⟩,⟨Z1213,Z5127,Z1213,Z1213⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5720,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u64 Z2860 64),Z6594,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4330,Z7700,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1400,Z5268,Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z5994,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3072 60),(R Z6767 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z6979 u88 88),(R u65 Z63 65)⟩,⟨Z984,(R Z4762 u72 72),Z984,Z984⟩,⟨(R u80 Z1638 80),Z5464,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),(R Z6202 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3691,(R Z7240 u104 104),Z262⟩,⟨Z1118,(R Z4866 u72 72),Z1118,Z1118⟩,⟨(R Z1947 u34 34),Z5612,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2771,Z6444,Z2771,Z2771⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4045 u72 72) u127 127),Z7533,(R u106 Z495 106)⟩,⟨(R u93 Z1281 93),Z5155,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨Z2942,Z6636,Z2942,Z2942⟩⟩,⟨⟨(R Z745 u16 16),(R Z4419 u127 127),Z7789,(R Z745 u16 16)⟩,⟨(R u60 Z1422 60),(R Z5306 u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2332 45),Z6022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6810 u104 104),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,Z7029,(R u1 Z101 1)⟩,⟨Z1001,(R Z4784 u72 72),Z1001,Z1001⟩,⟨(R Z1788 u39 39),(R Z5502 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6252,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3763,Z7314,(R Z299 u72 72)⟩,⟨Z1152,(R (R Z4903 u72 72) u127 127),Z1152,Z1152⟩,⟨(R u103 Z2022 103),Z5653,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,(R Z6480 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z550,(R Z4186 u127 127),(R (R Z7570 u88 88) u104 104),Z550⟩,⟨Z1333,Z5199,Z1333,Z1333⟩,⟨Z2233,Z5807,Z2233,Z2233⟩,⟨(R u60 Z3006 60),Z6682,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4518,Z7833,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1468 29),Z5347,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6058,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6837,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3564,Z7088,(R u12 Z146 12)⟩,⟨Z1024,(R Z4807 u72 72),Z1024,Z1024⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨Z2651,(R Z6356 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z347 u72 72),Z3832,Z7368,(R Z347 u72 72)⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨Z2049,Z5694,Z2049,Z2049⟩,⟨Z2844,Z6520,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z573 12),Z4247,(R (R Z7635 u88 88) u104 104),(R u12 Z573 12)⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨(R u106 Z2269 106),Z5935,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3056 60),Z6728,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z904,Z4599,Z904,Z904⟩,⟨(R u93 Z1497 93),Z5385,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2452 64),Z6096,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3341,Z6869,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3401,Z6950,(R u65 Z28 65)⟩,⟨Z959,Z4714,Z959,Z959⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6158,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7165,(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R (R Z4848 u72 72) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),Z5593,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2744,(R Z6418 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z441 65),(R Z3986 u72 72),(R Z7505 u88 88),(R u65 Z441 65)⟩,⟨Z1217,Z5133,Z1217,Z1217⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5738,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6606 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4354,Z7725,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z5275,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R Z5999 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6773,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z6989,(R u65 Z67 65)⟩,⟨Z989,(R (R Z4767 u72 72) u127 127),Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5471,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6214,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z281,Z3721,Z7263,Z281⟩,⟨Z1127,(R Z4872 u72 72),Z1127,Z1127⟩,⟨(R u98 Z1956 98),Z5620,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2775,(R Z6452 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z506 u76 76),Z4126,(R Z7540 u104 104),(R Z506 u76 76)⟩,⟨(R u93 Z1293 93),Z5161,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2213,Z5775,Z2213,Z2213⟩,⟨(R u60 Z2961 60),Z6648,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z750,Z4450,(R Z7798 u104 104),Z750⟩,⟨(R u60 Z1428 60),Z5313,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2339 45),Z6031,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6818 u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,(R Z7045 u104 104),(R u65 Z115 65)⟩,⟨Z1005,(R Z4790 u72 72),Z1005,Z1005⟩,⟨(R u103 Z1797 103),Z5516,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),Z6268,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,Z3794,Z7321,Z314⟩,⟨Z1160,Z5063,Z1160,Z1160⟩,⟨(R (R u103 Z2026 103) u104 104),Z5661,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2812 u39 39),(R Z6488 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z556,Z4198,(R Z7576 u88 88),Z556⟩,⟨Z1347,(R Z5207 u127 127),Z1347,Z1347⟩,⟨Z2238,(R Z5813 u127 127),Z2238,Z2238⟩,⟨Z3025,Z6696,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4534,Z7844,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1474 29),Z5361,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z6070 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6851,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3572,Z7092,(R u12 Z159 12)⟩,⟨Z1031,(R (R Z4812 u72 72) u127 127),Z1031,Z1031⟩,⟨Z1836,Z5547,Z1836,Z1836⟩,⟨Z2666,(R Z6370 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z359,Z3860,(R Z7375 u104 104),Z359⟩,⟨(R Z1197 u88 88),Z5100,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2054 u39 39),Z5700,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u64 Z2848 64),(R Z6570 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4258,(R Z7641 u88 88),(R u12 Z580 12)⟩,⟨Z1382,Z5248,Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),Z6735,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z920,(R Z4618 u127 127),Z920,Z920⟩,⟨(R u29 Z1502 29),Z5406,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6116,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z6894,(R u1 Z6 1)⟩,⟨Z930,Z4687,Z930,Z930⟩,⟨(R u29 Z1508 29),Z5413,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z6128,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3591,(R Z7111 u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1040 u88 88),(R (R Z4825 u72 72) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1844 u34 34),(R Z5558 u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2678 u124 124),Z6382,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z369,Z3875,Z7395,Z369⟩,⟨Z1203,Z5110,Z1203,Z1203⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5708,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2853,Z6580,Z2853,Z2853⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4306,(R (R Z7661 u88 88) u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨(R u45 Z2302 45),Z5976,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6743,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z6959 u88 88),(R u1 Z36 1)⟩,⟨Z969,(R Z4751 u72 72),Z969,Z969⟩,⟨(R u93 Z1582 93),Z5448,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3653,(R Z7203 u88 88),Z247⟩,⟨Z1098,(R Z4855 u72 72),Z1098,Z1098⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5602,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2758,Z6428,Z2758,Z2758⟩⟩,⟨⟨Z459,(R Z4002 u72 72),Z7513,Z459⟩,⟨Z1224,Z5142,Z1224,Z1224⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5745,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u49 Z2908 49),(R Z6616 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4370,(R Z7774 u104 104),(R Z695 u16 16)⟩,⟨Z1413,(R Z5284 u127 127),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z6795,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7009 u104 104),Z88⟩,⟨Z994,(R Z4774 u72 72),Z994,Z994⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5479,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u49 Z2577 49),Z6228,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3738,Z7285,Z292⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4892 u72 72),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u98 Z1969 98),Z5641,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2780,(R Z6466 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z518 12),Z4147,Z7546,(R u12 Z518 12)⟩,⟨Z1321,(R Z5182 u127 127),Z1321,Z1321⟩,⟨Z2220,Z5784,Z2220,Z2220⟩,⟨(R u106 Z2989 106),Z6664,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z767,Z4470,(R Z7808 u104 104),Z767⟩,⟨Z1441,(R Z5326 u127 127),Z1441,Z1441⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6048,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6824 u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z7064,(R u65 Z126 65)⟩,⟨Z1010,(R (R Z4798 u72 72) u127 127),Z1010,Z1010⟩,⟨(R u103 Z1809 103),Z5526,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z6280,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3817,(R (R Z7335 u88 88) u104 104),Z340⟩,⟨Z1172,Z5079,Z1172,Z1172⟩,⟨Z2042,Z5670,Z2042,Z2042⟩,⟨(R u103 Z2823 103),Z6506,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4215,(R Z7606 u104 104),(R Z561 u76 76)⟩,⟨(R Z1355 u94 94),Z5217,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u12 Z2249 12),Z5858,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6719 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z5371,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6082,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R Z6909 u104 104),(R u65 Z19 65)⟩,⟨Z934,Z4695,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R Z6140 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3596,(R Z7137 u104 104),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1050 29),(R Z4833 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1852,Z5577,Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z6396,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3880,(R Z7493 u104 104),(R Z377 u16 16)⟩,⟨Z1208,Z5121,Z1208,Z1208⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5715,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u64 Z2857 64),Z6588,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4319,(R Z7671 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨(R u45 Z2310 45),(R Z5984 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6758,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z6975 u88 88),(R u1 Z41 1)⟩,⟨Z980,(R Z4756 u72 72),Z980,Z980⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6192,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3675,(R Z7227 u88 88),Z256⟩,⟨Z1114,(R Z4862 u72 72),Z1114,Z1114⟩,⟨Z1940,(R Z5607 u127 127),Z1940,Z1940⟩,⟨Z2768,Z6436,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z471 12),(R Z4031 u72 72),Z7520,(R u12 Z471 12)⟩,⟨(R u29 Z1255 29),Z5148,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,(R Z5752 u127 127),Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6630,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,Z4406,Z7782,Z715⟩,⟨(R u12 Z1419 12),(R Z5302 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2328 109),Z6016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z6806 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,Z7016,(R u1 Z92 1)⟩,⟨Z998,(R Z4780 u72 72),Z998,Z998⟩,⟨Z1774,(R Z5498 u127 127),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R Z6246 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,Z7311,(R Z296 u72 72)⟩,⟨Z1148,(R (R Z4897 u72 72) u127 127),Z1148,Z1148⟩,⟨(R u103 Z2019 103),Z5648,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2785,(R Z6474 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z524,Z4170,Z7559,Z524⟩,⟨Z1329,(R Z5189 u127 127),Z1329,Z1329⟩,⟨Z2224,Z5803,Z2224,Z2224⟩,⟨(R Z2994 u124 124),Z6676,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4510 u127 127),Z7818,(R u80 Z813 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5336,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2364 109),(R Z6054 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3274 64),(R Z6831 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,Z7084,(R u65 Z130 65)⟩,⟨Z1018,(R Z4802 u72 72),Z1018,Z1018⟩,⟨Z1823,(R Z5531 u127 127),Z1823,Z1823⟩,⟨(R u60 Z2645 60),Z6350,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3824,Z7351,(R u103 Z344 103)⟩,⟨Z1190,Z5089,Z1190,Z1190⟩,⟨Z2046,Z5676,Z2046,Z2046⟩,⟨Z2840,Z6514,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z567 12),Z4238,Z7618,(R u12 Z567 12)⟩,⟨Z1360,(R Z5234 u127 127),Z1360,Z1360⟩,⟨(R u12 Z2260 12),(R Z5865 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6724,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z894,Z4567,Z894,Z894⟩,⟨(R u93 Z1494 93),Z5378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 Z2443 64),Z6090,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R Z6924 u104 104),(R u65 Z24 65)⟩,⟨Z954,(R Z4705 u127 127),Z954,Z954⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z218,Z3616,(R Z7147 u104 104),Z218⟩,⟨(R u93 Z1070 93),(R Z4840 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1859 98),(R Z5583 u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2720 113),Z6408,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,Z3886,(R Z7501 u88 88),Z429⟩,⟨Z1214,Z5128,Z1214,Z1214⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5721,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨Z2863,Z6596,Z2863,Z2863⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4331,Z7703,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1402,Z5271,Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3076 60),Z6768,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R Z6980 u88 88),(R u65 Z64 65)⟩,⟨Z985,(R Z4763 u72 72),Z985,Z985⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5467,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z6206,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3716,(R Z7257 u104 104),Z263⟩,⟨Z1119,(R (R Z4867 u72 72) u127 127),Z1119,Z1119⟩,⟨Z1948,Z5613,Z1948,Z1948⟩,⟨Z2772,(R Z6449 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z502,(R (R Z4046 u72 72) u127 127),Z7534,Z502⟩,⟨(R u93 Z1286 93),(R Z5156 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨Z2946,Z6638,Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),Z4422,Z7792,(R Z746 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5308,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2333 45),Z6024,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3209 u94 94),Z6812,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3512,Z7039,(R u1 Z102 1)⟩,⟨Z1002,(R Z4785 u72 72),Z1002,Z1002⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6258,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3765,Z7316,Z300⟩,⟨Z1154,Z5057,Z1154,Z1154⟩,⟨(R u103 Z2023 103),Z5657,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2808 u39 39),(R Z6482 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z551,(R Z4187 u127 127),(R Z7571 u88 88),Z551⟩,⟨Z1335,Z5202,Z1335,Z1335⟩,⟨Z2235,Z5809,Z2235,Z2235⟩,⟨(R u60 Z3008 60),Z6684,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4519,Z7834,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1469 29),(R Z5351 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),Z6060,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3278 64),(R Z6848 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3566,Z7089,(R u12 Z150 12)⟩,⟨Z1025,(R Z4808 u72 72),Z1025,Z1025⟩,⟨Z1827,(R Z5541 u127 127),Z1827,Z1827⟩,⟨Z2660,Z6358,Z2660,Z2660⟩⟩,⟨⟨Z354,Z3847,(R Z7370 u104 104),Z354⟩,⟨Z1194,Z5096,Z1194,Z1194⟩,⟨Z2050,Z5696,Z2050,Z2050⟩,⟨(R u64 Z2845 64),Z6524,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4250 u127 127),(R Z7636 u88 88),(R u12 Z574 12)⟩,⟨Z1374,Z5242,Z1374,Z1374⟩,⟨(R u106 Z2270 106),Z5953,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6729,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z906,Z4602,Z906,Z906⟩,⟨(R u93 Z1498 93),(R Z5389 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),Z6106,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,(R Z6951 u104 104),(R u65 Z29 65)⟩,⟨Z960,(R Z4718 u127 127),Z960,Z960⟩,⟨(R u29 Z1568 29),Z5439,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6162,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z7176 u88 88),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z4849 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5594,Z1871,Z1871⟩,⟨Z2749,(R Z6420 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),(R Z3990 u72 72),(R Z7506 u88 88),(R u65 Z446 65)⟩,⟨Z1218,Z5134,Z1218,Z1218⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5739,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6608 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z671,Z4355,(R Z7769 u104 104),Z671⟩,⟨Z1409,(R Z5276 u127 127),Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6000 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6776,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3488,Z6990,(R u98 (R u65 Z68 65) 98)⟩,⟨Z990,(R Z4768 u72 72),Z990,Z990⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5472 u127 127),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2557 113),Z6216,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z3724,(R Z7265 u104 104),Z282⟩,⟨Z1128,(R Z4874 u72 72),Z1128,Z1128⟩,⟨(R u98 Z1957 98),Z5621,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2776,(R Z6458 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z512,Z4130,(R Z7541 u104 104),Z512⟩,⟨(R u93 Z1299 93),Z5163,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2214,Z5777,Z2214,Z2214⟩,⟨(R Z2971 u42 42),Z6654,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u80 Z755 80),Z4451,(R Z7801 u104 104),(R u80 Z755 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5317,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6034,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u64 Z3266 64),(R Z6820 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z7054,(R u65 Z116 65)⟩,⟨Z1006,(R Z4793 u72 72),Z1006,Z1006⟩,⟨(R u103 Z1798 103),(R Z5520 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6270,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3795,Z7323,Z321⟩,⟨Z1161,Z5067,Z1161,Z1161⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5662 u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2816 103),Z6498,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z557,Z4202,(R Z7580 u104 104),Z557⟩,⟨Z1348,Z5210,Z1348,Z1348⟩,⟨Z2239,(R Z5816 u127 127),Z2239,Z2239⟩,⟨Z3041,Z6702,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4535,Z7846,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1476 29),(R Z5362 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2398 45),Z6074,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6853,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3574,Z7093,(R u12 Z161 12)⟩,⟨Z1035,(R Z4816 u72 72),Z1035,Z1035⟩,⟨Z1837,Z5549,Z1837,Z1837⟩,⟨Z2667,(R Z6372 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z360,Z3861,Z7381,Z360⟩,⟨(R Z1198 u88 88),(R Z5101 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2055 u39 39),(R Z5701 u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u64 Z2849 64),(R Z6572 u104 104),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4270,(R (R Z7652 u88 88) u104 104),(R u12 Z581 12)⟩,⟨Z1383,Z5249,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z5962,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),(R Z6736 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z921,(R Z4619 u127 127),Z921,Z921⟩,⟨(R u29 Z1503 29),(R Z5407 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z6904,(R u1 Z7 1)⟩,⟨Z931,(R Z4691 u127 127),Z931,Z931⟩,⟨(R u29 Z1509 29),(R Z5414 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2501 49),Z6134,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3593,(R Z7112 u88 88),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1041 u88 88),(R Z4828 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1846 98),Z5572,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2679 u124 124),Z6384,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z372,Z3877,(R Z7489 u88 88),Z372⟩,⟨Z1204,(R Z5114 u127 127),Z1204,Z1204⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5711,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u64 Z2854 64),Z6582,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4310 u127 127),(R (R Z7662 u88 88) u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨Z1391,(R Z5257 u127 127),Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z5978,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3066 60),(R Z6752 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R Z6971 u88 88),(R u1 Z37 1)⟩,⟨Z970,(R Z4752 u72 72),Z970,Z970⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z6186 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z249,Z3656,Z7206,Z249⟩,⟨Z1107,(R Z4857 u72 72),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5603,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2760,Z6430,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z460 12),(R Z4006 u72 72),(R Z7514 u104 104),(R u12 Z460 12)⟩,⟨Z1226,Z5143,Z1226,Z1226⟩,⟨(R u106 Z2185 106),(R Z5746 u127 127),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2921 113),(R Z6618 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4374,Z7776,Z696⟩,⟨Z1414,Z5298,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3169 64),(R Z6798 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7011 u104 104),(R u1 Z89 1)⟩,⟨Z995,(R Z4775 u72 72),Z995,Z995⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5480 u127 127),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u49 Z2578 49),Z6238,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z293,Z3741,Z7307,Z293⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4893 u72 72) u127 127),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1974 u104 104),Z5643,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,(R Z6468 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z519 12),Z4151,Z7548,(R u12 Z519 12)⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨Z2221,(R Z5785 u127 127),Z2221,Z2221⟩,⟨Z2990,Z6666,Z2990,Z2990⟩⟩,⟨⟨Z776,Z4494,(R Z7809 u104 104),Z776⟩,⟨Z1444,Z5328,Z1444,Z1444⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6050,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6826 u88 88),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7066,(R u65 Z127 65)⟩,⟨Z1014,(R Z4799 u72 72),Z1014,Z1014⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3818,(R Z7336 u88 88),(R u103 Z341 103)⟩,⟨Z1173,Z5083,Z1173,Z1173⟩,⟨Z2043,(R Z5671 u127 127),Z2043,Z2043⟩,⟨(R u103 Z2829 103),Z6508,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4219,(R Z7607 u104 104),(R Z562 u76 76)⟩,⟨(R Z1356 u94 94),(R Z5221 u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u60 Z2250 60),(R Z5859 u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3049 u124 124),Z6720,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4550 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5372 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6084,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3320,(R Z6859 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z6910,(R u65 Z20 65)⟩,⟨Z936,Z4701,Z936,Z936⟩,⟨(R u29 Z1555 29),Z5425,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6142,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3613,Z7143,(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1051 29),(R Z4834 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1853,Z5579,Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R Z6402 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,Z7494,(R Z378 u16 16)⟩,⟨Z1209,Z5122,Z1209,Z1209⟩,⟨(R u106 Z2165 106),(R Z5716 u127 127),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u64 Z2858 64),Z6590,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4322,(R Z7676 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,Z5266,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z5986,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6759,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R Z6976 u88 88),(R u1 Z43 1)⟩,⟨Z981,(R Z4758 u72 72),Z981,Z981⟩,⟨(R u64 Z1624 64),Z5459,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z6198,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z259,Z3677,(R (R Z7230 u88 88) u104 104),Z259⟩,⟨Z1116,(R Z4863 u72 72),Z1116,Z1116⟩,⟨(R Z1945 u34 34),Z5608,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2769,Z6440,Z2769,Z2769⟩⟩,⟨⟨Z491,(R Z4034 u72 72),(R Z7531 u104 104),Z491⟩,⟨(R u29 Z1260 29),Z5152,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2204,Z5755,Z2204,Z2204⟩,⟨(R u113 Z2934 113),Z6632,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z722 u94 94),Z4414,Z7784,(R Z722 u94 94)⟩,⟨(R u60 Z1420 60),Z5303,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨(R (R Z3206 u94 94) u128 128),Z6807,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,Z7020,(R u1 Z99 1)⟩,⟨Z999,(R Z4782 u72 72),Z999,Z999⟩,⟨(R Z1786 u39 39),Z5499,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6247 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3760,(R Z7312 u104 104),(R Z297 u72 72)⟩,⟨Z1149,(R Z4899 u72 72),Z1149,Z1149⟩,⟨(R u103 Z2020 103),(R Z5649 u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,(R Z6476 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z528,Z4171,Z7562,Z528⟩,⟨Z1330,(R Z5192 u127 127),Z1330,Z1330⟩,⟨Z2225,Z5805,Z2225,Z2225⟩,⟨Z2999,Z6678,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z819 80),Z4514,Z7821,(R u80 Z819 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5339 u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),(R Z6055 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6833,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3550,Z7086,Z139⟩,⟨Z1019,(R Z4803 u72 72),Z1019,Z1019⟩,⟨Z1824,Z5532,Z1824,Z1824⟩,⟨(R u60 Z2646 60),Z6352,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3825,(R Z7362 u104 104),(R u103 Z345 103)⟩,⟨Z1191,Z5090,Z1191,Z1191⟩,⟨Z2047,(R Z5679 u127 127),Z2047,Z2047⟩,⟨Z2841,Z6516,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z568 12),Z4239,Z7619,(R u12 Z568 12)⟩,⟨Z1368,Z5235,Z1368,Z1368⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5868 u127 127),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3054 60),Z6725,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z900,Z4571,Z900,Z900⟩,⟨(R u93 Z1495 93),Z5380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 Z2447 64),Z6092,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3335,Z6864,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z6930,(R u65 Z25 65)⟩,⟨Z957,(R Z4706 u127 127),Z957,Z957⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,Z7158,(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R Z4843 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1860 98),(R Z5586 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2731,Z6414,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u72 72),(R Z7503 u88 88),(R u65 Z434 65)⟩,⟨Z1215,Z5129,Z1215,Z1215⟩,⟨(R u106 Z2174 106),Z5723,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2867,(R Z6602 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4334,(R Z7706 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z5272,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z5997 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6770,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3464,(R Z6984 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨Z986,(R Z4764 u72 72),Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6210,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z267,Z3718,Z7259,Z267⟩,⟨Z1120,(R Z4870 u72 72),Z1120,Z1120⟩,⟨(R Z1949 u34 34),Z5615,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2773,(R Z6450 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4047 u72 72) u127 127),Z7537,(R u106 Z503 106)⟩,⟨(R u93 Z1287 93),Z5159,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R Z5760 u127 127),Z2211,Z2211⟩,⟨(R u60 Z2950 60),Z6644,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4426,Z7794,(R Z747 u16 16)⟩,⟨(R u12 Z1425 12),(R Z5309 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2337 45),Z6029,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3216 64),Z6813,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R Z7041 u88 88),(R u1 Z103 1)⟩,⟨Z1003,(R Z4786 u72 72),Z1003,Z1003⟩,⟨(R Z1791 u39 39),(R Z5505 u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6260,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z3773,Z7318,Z305⟩,⟨Z1155,Z5058,Z1155,Z1155⟩,⟨(R (R u103 Z2024 103) u104 104),Z5658,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z6484 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z554,Z4190,(R Z7572 u88 88),Z554⟩,⟨Z1337,Z5203,Z1337,Z1337⟩,⟨Z2236,(R Z5810 u127 127),Z2236,Z2236⟩,⟨(R u60 Z3009 60),Z6692,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4530,Z7835,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1470 29),Z5358,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z6066,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3279 64),Z6849,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3568,Z7090,(R u12 Z152 12)⟩,⟨Z1029,(R Z4809 u72 72),Z1029,Z1029⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨Z2661,Z6366,Z2661,Z2661⟩⟩,⟨⟨Z356,Z3854,(R Z7371 u104 104),Z356⟩,⟨(R Z1195 u88 88),Z5097,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2052 u39 39),(R Z5697 u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2846,Z6525,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z575 12),(R Z4251 u127 127),(R Z7637 u88 88),(R u12 Z575 12)⟩,⟨Z1380,Z5243,Z1380,Z1380⟩,⟨(R u106 Z2279 106),Z5954,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6732,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z907,Z4603,Z907,Z907⟩,⟨(R (R u93 Z1499 93) u94 94),Z5403,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u80 Z2468 80),Z6108,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3352,Z6872,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,Z6952,(R u65 Z31 65)⟩,⟨Z962,(R Z4719 u127 127),Z962,Z962⟩,⟨(R u29 Z1569 29),(R Z5442 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6164,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7180 u104 104),(R u65 Z233 65)⟩,⟨Z1091,(R Z4850 u72 72),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5596,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z6422,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),(R Z3991 u72 72),(R Z7508 u88 88),(R u65 Z447 65)⟩,⟨Z1220,Z5136,Z1220,Z1220⟩,⟨(R u106 Z2178 106),Z5741,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6610 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4362,(R Z7770 u104 104),(R Z692 u16 16)⟩,⟨Z1410,Z5279,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6002,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6777,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R Z7001 u104 104),(R u65 Z69 65)⟩,⟨Z991,(R Z4769 u72 72),Z991,Z991⟩,⟨(R u98 Z1750 98),Z5475,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6218,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z283,Z3733,(R Z7266 u104 104),Z283⟩,⟨Z1131,(R (R Z4875 u72 72) u127 127),Z1131,Z1131⟩,⟨Z1960,(R Z5624 u127 127),Z1960,Z1960⟩,⟨Z2777,(R Z6460 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z513 12),Z4134,(R Z7542 u104 104),(R u12 Z513 12)⟩,⟨Z1304,(R Z5164 u127 127),Z1304,Z1304⟩,⟨Z2217,(R Z5778 u127 127),Z2217,Z2217⟩,⟨(R u106 Z2978 106),Z6656,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 Z756 80),Z4454,(R Z7803 u104 104),(R u80 Z756 80)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5318,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2357 109),Z6036,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3267 64),(R (R Z6821 u88 88) u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R Z7056 u88 88),(R u65 Z117 65)⟩,⟨Z1007,(R Z4794 u72 72),Z1007,Z1007⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3799,Z7326,(R Z323 u39 39)⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u104 104),Z5663,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2817,Z6500,Z2817,Z2817⟩⟩,⟨⟨Z558,Z4206,Z7582,Z558⟩,⟨Z1349,Z5212,Z1349,Z1349⟩,⟨Z2240,Z5853,Z2240,Z2240⟩,⟨Z3045,Z6704,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4538,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),Z5363,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6077,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3284 64),Z6854,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z164,Z3575,(R Z7095 u88 88),Z164⟩,⟨(R Z1036 u88 88),(R Z4820 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,(R Z5550 u127 127),Z1838,Z1838⟩,⟨Z2673,Z6374,Z2673,Z2673⟩⟩,⟨⟨Z363,Z3866,Z7385,Z363⟩,⟨(R Z1199 u88 88),Z5103,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2056,Z5703,Z2056,Z2056⟩,⟨Z2850,Z6574,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z585 12),Z4293,(R Z7655 u88 88),(R u12 Z585 12)⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨(R u45 Z2299 45),Z5966,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3062 60),Z6737,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z922,Z4675,Z922,Z922⟩,⟨(R u29 Z1505 29),Z5408,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z6120,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3366,Z6887,Z3366,Z3366⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36895 ok36895)
