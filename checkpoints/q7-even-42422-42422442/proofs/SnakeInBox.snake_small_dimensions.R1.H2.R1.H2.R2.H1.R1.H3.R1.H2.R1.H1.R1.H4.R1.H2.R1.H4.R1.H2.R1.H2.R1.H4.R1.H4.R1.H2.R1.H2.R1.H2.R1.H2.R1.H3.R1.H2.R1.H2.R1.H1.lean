import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 1302683) (lf 112159850332200) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 135250333204488) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 129754720993312) (lf 1827037) (lf 1827037))) (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 107760394469408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1107994373138202692) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365067) (lf 1008892084880957468) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349415) (lf 8265105202209998159902) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1062958374113345606) (lf 114912724082829) (lf 114912724082829)) (lf 1648378493627318318)) (node (node (lf 6641530511650192507012) (lf 954868679756505152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 117659824472116) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 1107975677816373262) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 12886081600) (lf 1302559) (lf 1302559)) (node (lf 1548445) (lf 135250333237260) (lf 1548445) (lf 1548445)) (node (lf 6241820701) (lf 7305658340891777351716) (lf 6241820701) (lf 6241820701))) (node (node (lf 684626317392527492) (lf 86871082819614) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 900805692213231644) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503909063) (lf 882795697320525860) (lf 15503909063) (lf 15503909063)) (lf 827461)) (node (node (lf 114908697059469) (lf 1008893184392585246) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524477583) (lf 963880277192015912) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 134156391768174) (lf 14966988999) (lf 14966988999)) (lf 16443662517)) (node (node (lf 84022336846697872777953286) (lf 963886874261880899) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 8707601874500905631764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162391))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749213) (lf 7379400274593406222360) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292319) (lf 698140415546802196) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 7674728330355460833316) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143932939) (lf 123154966773827) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 134151559929894) (lf 110514274869385) (lf 110514274869385)) (lf 7449927719)) (node (node (lf 12013707411) (lf 783720896249823267) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 109962706092076) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770662473870) (lf 972885280778911752) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1040507)) (node (node (lf 6715326495144419672198) (lf 83572547715096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 117661435084876) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 972867689532129302) (lf 135804116164807) (lf 135804116164807)) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 963853888912687128) (lf 1466531) (lf 1466531)) (node (lf 106115490054320) (lf 882790749182656534) (lf 106115490054320) (lf 106115490054320)) (node (lf 6510338081) (lf 972885282792177702) (lf 6510338081) (lf 6510338081))) (node (node (lf 95118293049477) (lf 963853888912908312) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 7527046288075924013086) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 130854233006190) (lf 13758980235) (lf 13758980235)) (lf 16040943819)) (node (node (lf 83417800140907063963435012) (lf 918829986595848227) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995944592) (lf 109962840309806) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 1098968478427414540) (lf 123709085524113) (lf 123709085524113)) (lf 1148553160883421374)) (node (node (lf 101715094462613) (lf 954848892573876252) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 698136016694919176) (lf 499763) (lf 499763)) (node (lf 119311307448473) (lf 1062939679260966944) (lf 119311307448473) (lf 119311307448473)) (lf 3440941)))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 18143888187405) (lf 1179688) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 85221546655756) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 135253084110880) (lf 1827027) (lf 1827027))) (node (node (lf 9740205143286557491204) (lf 3539315) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120682653817520134) (lf 123155503644696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 114359611818016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 135254427336772) (lf 1925351) (lf 1925351))) (node (node (lf 9731956871) (lf 89620801191966) (lf 9731956871) (lf 9731956871)) (node (lf 61026184060943) (lf 139648580960286) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 118761215713360) (lf 114912724033677) (lf 114912724033677)) (lf 140203773452463)) (node (node (lf 7822230220957683957892) (lf 12885450816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 105565330604086) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 6051207677487115059220) (lf 119311307530389) (lf 119311307530389)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86440483642843358226989070) (lf 13422952520) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592287) (lf 738675560569667598) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 828759099465662500) (lf 1843421) (lf 1843421))) (node (node (lf 900803498022609030) (lf 94568939913260) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288670245) (lf 94568469331996) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453701) (lf 1062939682415673380) (lf 44535120453701) (lf 44535120453701)) (lf 6778560549)) (node (node (lf 97316510998665) (lf 94568939094056) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384971407) (lf 14362001448) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730767) (lf 792708304429383688) (lf 16040730767) (lf 16040730767)) (lf 1103514964915290292)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396149973036711958) (lf 8265105220901695832128) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 12617996332616565440534) (lf 1107994369916977172) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293663) (lf 85772107743256) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 882790749048438804) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 8707755005684329529380) (lf 1843423) (lf 1843423))) (node (node (lf 9887797121270128132100) (lf 1597584) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416805) (lf 8265096193911231774748) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 891809493645049904) (lf 119311039013061) (lf 119311039013061)) (lf 16040911015)) (node (node (lf 7748434236364146507923) (lf 900814494413422636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 117659287601196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791060552) (lf 6051198665889813790732) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16376496348)) (node (node (lf 7896026205551489900678) (lf 864774701003046936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 117661971955796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 135252279476246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (node (lf 55528894308389) (lf 94568200896536) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 1062934734277804054) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 972885283463266352) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7526974222789667537028) (lf 711654507528044572) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 98966650126366) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 936856480001851419) (lf 44535388921925) (lf 44535388921925)) (lf 1639370194860933196)) (node (node (lf 117108257235091) (lf 954862082686738484) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 7718215763) (lf 1108015260101345292) (lf 7718215763) (lf 7718215763)) (lf 794689)) (node (node (lf 119309428007063) (lf 86871082598430) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 738675560167014408) (lf 417835) (lf 417835)) (node (lf 1008925627905638552) (lf 792724797103849504) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 85837127663781805736280076) (lf 11678122030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559213) (lf 101165472776204) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 118761215098912) (lf 1728667) (lf 1728667))) (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 819750800901554310) (lf 7084261378811794538524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 129752774836256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1062968273274765392) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 864780749256523806) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 11543085096) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 129756868862060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1666398940054569010)) (node (node (lf 47830433718291) (lf 918844288233209928) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 116560447045686) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 135249862590484) (lf 121510599237781) (lf 121510599237781)) (lf 3260685))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 14362476630) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 882790748645785614) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1098975077107892260) (lf 14832803997) (lf 14832803997))) (node (node (lf 2885804043) (lf 105562780491840) (lf 2885804043) (lf 2885804043)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 792724804284579878) (lf 44535120453641) (lf 44535120453641)) (lf 16443547845)) (node (node (lf 792713258540826760) (lf 109962102112296) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131404458745999) (lf 6641611587432091074604) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966907023) (lf 828752500516749320) (lf 14966907023) (lf 14966907023)) (lf 140204310323383)) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 139650862661696) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 118757322391574) (lf 119311441748167) (lf 119311441748167)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 53330676293657) (lf 7526983234382605828120) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779502624) (lf 118757658886164) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 17114587351) (lf 8707800041680603316260) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 734173610880778264) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 9371954881531346681884) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972891882211819716) (lf 1071953478740197424) (lf 972891882211819716) (lf 972891882211819716)) (lf 843849)) (node (node (lf 29139004465171) (lf 963864884029186092) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 98967723868206) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432137) (lf 101164465258508) (lf 14027432137) (lf 14027432137)) (lf 134156258083004)) (node (node (lf 13745439023113) (lf 711654512695427100) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 123159664394326) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1108015260772433942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 7084369463003828371480) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 90168208162848) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 891820490707484740) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980976582788) (lf 783715955829489692) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 7527136360068471586846) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 118760410406980) (lf 44535388872717) (lf 44535388872717)) (lf 15906726061)) (node (node (lf 99516339658901) (lf 1144013269854871604) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 6125057700878335901710) (lf 16309215443) (lf 16309215443)) (lf 3219847)) (node (node (lf 119309428007049) (lf 900806796556959774) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 882780298318929928) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1071947978161569824) (lf 778333) (lf 778333)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 12080775220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 118757658820620) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 135255903027232) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 86871887822876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 747687708499165220) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 135256306712684) (lf 1990819) (lf 1990819))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510375) (lf 12080021544) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 134156257550444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880275)) (node (node (lf 30238650327059) (lf 1008918473160097859) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 7231862348601457147924) (lf 134705007206597) (lf 134705007206597)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459926) (lf 5829873772398985314328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 118757658837006) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 118759605174308) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 112159850332227) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 7527136358968959959068) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 936839992360697894) (lf 4899512329) (lf 4899512329)) (lf 909415)) (node (node (lf 936845489248239752) (lf 112163272884264) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8781505959783715651726) (lf 9371765739143089799212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480043151502) (lf 972868788104249352) (lf 999913480043151502) (lf 999913480043151502)) (lf 1144050111280365750)) (node (node (lf 118208171532435) (lf 17046683715) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 828752501456273430) (lf 122610110881943) (lf 122610110881943)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 774702701744554008) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 82471626735638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 135254427074596) (lf 17114587295) (lf 17114587295))) (node (node (lf 112709673787525) (lf 864780748853870616) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 900806791724859422) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211803272) (lf 108864000450630) (lf 972891882211803272) (lf 972891882211803272)) (lf 7449976939)) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995961004) (lf 7527136368864564609070) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027399313) (lf 7231862344203410636812) (lf 14027399313) (lf 14027399313)) (lf 140204243271902)) (node (node (lf 1261025489527685140) (lf 810733704497758236) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 864792845495992472) (lf 107762542403652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509769) (lf 882795691481792544) (lf 123709622509769) (lf 123709622509769)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682631049378) (lf 8265006119719660945432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412128261) (lf 12349300768) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 135255769415788) (lf 876645) (lf 876645))) (node (node (lf 9961448981879698046982) (lf 918820090991370268) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488486540) (lf 7896107270340352737310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 134153573195844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1067481769849749676)) (node (node (lf 117110136316053) (lf 12214362166) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464594523139899412) (lf 112162266251316) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 46734814781461) (lf 7305649321597894688782) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 1269787) (lf 94567664025640) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 118757658787848) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 1071953475719790624) (lf 778315) (lf 778315)) (lf 3522869))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 90117) (lf 90117)) (node (lf 1269907) (lf 116557896908840) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 698136016963354636) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 16510287904) (lf 1810643) (lf 1810643))) (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 116558433779736) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 108856349032475) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 972891881875308612) (lf 1990885) (lf 1990885))) (node (node (lf 9731956875) (lf 10469531676) (lf 9731956875) (lf 9731956875)) (node (lf 26941189349391) (lf 117658348077086) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1071965573368102982) (lf 112713566560397) (lf 112713566560397)) (lf 17114718443)) (node (node (lf 7822122132367603810436) (lf 963875879145463872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531274456545656852) (lf 972885281181564942) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 18144022421519) (lf 1144019868133081152) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 698139315632504846) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 7674593222366639472676) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379382255801213173892) (lf 107212988088350) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670247) (lf 918820090991149084) (lf 3288670247) (lf 3288670247)) (node (lf 14430036103) (lf 891802896575283236) (lf 14430036103) (lf 14430036103)) (lf 827429)) (node (node (lf 97316511015049) (lf 10603749406) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221927) (lf 13422362664) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 135255903395950) (lf 16040730823) (lf 16040730823)) (lf 16443547861)) (node (node (lf 84023517438318590189256710) (lf 1008922871206674499) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 8265060184905422045248) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 118759605043220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 53328528793629) (lf 7526974227183351070744) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325175) (lf 738675560972320788) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 972885282657959972) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217805837) (lf 1179683) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 109961632350236) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013063) (lf 135251071557670) (lf 119311039013063) (lf 119311039013063)) (lf 6912794663)) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 7896125292435443646508) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 972886380290555912) (lf 1712209) (lf 1712209)) (lf 1007731)) (node (node (lf 7895918115861830975622) (lf 774702708455473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 123158993305676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 8707601875600417259542) (lf 135804116164759) (lf 135804116164759)) (lf 3244321))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 10200875032) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 882787998591647766) (lf 565315) (lf 565315)) (node (lf 6510321697) (lf 972886382303821862) (lf 6510321697) (lf 6510321697))) (node (node (lf 112710479093893) (lf 1008895936929988632) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 94568603549726) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925323) (lf 891820483057057819) (lf 1925323) (lf 1925323)) (lf 16040943787)) (node (node (lf 83418980840614172431630340) (lf 918829986596020270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 972885281047347212) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040481)) (node (node (lf 119307280507029) (lf 1008892088102420508) (lf 119307280507029) (lf 119307280507029)) (node (lf 1007677) (lf 698139315229851656) (lf 1007677) (lf 1007677)) (node (lf 123709622395033) (lf 1071946878649925664) (lf 123709622395033) (lf 123709622395033)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 85835946946058649289785356) (lf 900814493138354220) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 738675560435449868) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 936857579513495584) (lf 1827019) (lf 1827019))) (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 14495776795) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1108015263859441732) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 107212987236382) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 783720896249823272) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1062963871671484496) (lf 130306155323533) (lf 130306155323533)) (lf 17114718383)) (node (node (lf 7822230220957885309060) (lf 13087801408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447589) (lf 109963377180726) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 738671705165398036) (lf 134704470319301) (lf 134704470319301)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 86441664234464075638292494) (lf 1144024266179592264) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228309039) (lf 747682759824424974) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 7305703376888051138596) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803498022609028) (lf 94567664214060) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 2751766537) (lf 6715398554930970476572) (lf 2751766537) (lf 2751766537)) (node (lf 4899528773) (lf 1071946881670430756) (lf 4899528773) (lf 4899528773)) (lf 16443613413)) (node (node (lf 114908697043081) (lf 107213926793256) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015105872015) (lf 15033172008) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 882780298318970888) (lf 16040681671) (lf 16040681671)) (lf 140204310421719)) (node (node (lf 87421443301511) (lf 1144031961552699459) (lf 87421443301511) (lf 87421443301511)) (node (lf 1396146124410372118) (lf 117660629778496) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1540282755446358038) (lf 1108015260638216212) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 35736342732825) (lf 711652306692849688) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588483047582) (lf 882786899080019988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 1098987171735978020) (lf 17114603743) (lf 17114603743))) (node (node (lf 86321394720907) (lf 139647641436227) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416781) (lf 116558702215196) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 936845489918836784) (lf 114912455598217) (lf 114912455598217)) (lf 16577781959)) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879528) (lf 123156845821996) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184723389907016) (lf 6051207673089068548108) (lf 184723389907016) (lf 184723389907016)) (lf 16376496316)) (node (node (lf 7896026205551422750854) (lf 954846693550620696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 972885281718435862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 7084333434206809341976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 1071941933532561430) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 972886382974910512) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046280383705464964) (lf 878288799225069596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 7527091324072197799966) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 936856485035114564) (lf 42336231399437) (lf 42336231399437)) (lf 1639370194860933164)) (node (node (lf 99516339626131) (lf 963869282075697204) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 675618011578810382) (lf 14430150867) (lf 14430150867)) (lf 3162371)) (node (node (lf 101715094446217) (lf 774706006990356510) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 747682759421771784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 101166210138144) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 864790094165835828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 882790748511567884) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 135253889515552) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 7526983236581629083676) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 130852286480416) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1108015264664748112) (lf 1925315) (lf 1925315))) (node (node (lf 10671480971) (lf 864777994370547742) (lf 10671480971) (lf 10671480971)) (node (lf 91276186993368266130636814) (lf 900815587817930792) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 130856380489838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896691)) (node (node (lf 30238650343447) (lf 963880277192015939) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 9371900852629469298742) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 6125057704176870785044) (lf 134704738771141) (lf 134704738771141)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 105014031999119) (lf 15033565280) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 882783600545136654) (lf 8523341871) (lf 8523341871)) (node (lf 1810637) (lf 882806693040783396) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 107215269789760) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 100066027552796) (lf 3154468875) (lf 3154468875)) (node (lf 4899528713) (lf 101166211096614) (lf 4899528713) (lf 4899528713)) (lf 16443547813)) (node (node (lf 7674638247921714299016) (lf 109955995164712) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7010555477762724118670) (lf 6715398563727063498796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 7674584199774221926408) (lf 16040648847) (lf 16040648847)) (lf 140204310192311)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 112163608428616) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 135249996808214) (lf 135804250415315) (lf 135804250415315)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 10625612834976808796184) (lf 7895918115857467949080) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691389105) (lf 1062934734143586324) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 8781587017975575740452) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 878288798956634136) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651620) (lf 139648446742556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936859236700815496) (lf 134152231018544) (lf 936859236700815496) (lf 936859236700815496)) (lf 843817)) (node (node (lf 46731190509587) (lf 1008900880973979692) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526737) (lf 7084369475098456277038) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206733) (lf 135249325719564) (lf 15101206733) (lf 15101206733)) (lf 2089087)) (node (node (lf 18143619768329) (lf 85771570970652) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 139652339056726) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509781) (lf 747687700647411744) (lf 123709622509781) (lf 123709622509781)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 8264961083723387158552) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 91269867290656) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 118760410644548) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1171471) (lf 819740898585133084) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 8265006123018195828766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 118760410144836) (lf 59928820162573) (lf 59928820162573)) (lf 15906676941)) (node (node (lf 117108525703317) (lf 864791188510081078) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 8265006135112823734324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 6493992582353198022670) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 828746454143238280) (lf 918821195066474526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 882790748243132424) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 135251070599200) (lf 761939) (lf 761939)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 1144013271063314484) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548469) (lf 1062934733606715404) (lf 1548469) (lf 1548469)) (node (lf 6510321741) (lf 16510779424) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 83572547936280) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663461) (lf 9371657643955939688476) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 747687706351681572) (lf 13490512007) (lf 13490512007)) (lf 8929278100447367282850)) (node (node (lf 6420178585566483398790) (lf 918841536971112478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 900819985864507432) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415751) (lf 135255768793115) (lf 14027415751) (lf 14027415751)) (lf 16577880243)) (node (node (lf 47832446984211) (lf 13690830915) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 9371954895824997842998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 7305649324896429572116) (lf 134704470204565) (lf 134704470204565)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459918) (lf 702645107438092312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 1062934733740933134) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 1062950678135930916) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 112163273441356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 118758397141030) (lf 5436416009) (lf 5436416009)) (lf 843847)) (node (node (lf 1204243) (lf 1335336) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 7527136367765052981292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074081079438) (lf 882806691161735176) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1144050111280234678)) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 139651399532616) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 7231862349700968775702) (lf 135804250415303) (lf 135804250415303)) (lf 3408159))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 783709901133512728) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 738675561106538518) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 1108015261711958052) (lf 1843297) (lf 1843297))) (node (node (lf 95118293082253) (lf 878307490654584856) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 918821190502776862) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328511995280900106) (lf 114361558589520) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16040960235)) (node (node (lf 46732801155093) (lf 1144008871808360492) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409680) (lf 8265006131814288850990) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101206673) (lf 7305649320498383061004) (lf 15101206673) (lf 15101206673)) (lf 140204243271870)) (node (node (lf 1261021641035644936) (lf 864776900026302492) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717040857240) (lf 129752774959212) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509721) (lf 891802890870751264) (lf 123709622509721) (lf 123709622509721)) (lf 3375401))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 1026915284114751620) (lf 105563317338136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 12349038624) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 7674737355146901635140) (lf 827459) (lf 827459))) (node (node (lf 1215988393071165446) (lf 918841536836894748) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 135253084823620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 99516339626117) (lf 1144014369366499382) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387141674136125476) (lf 8265096207105371308084) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1531274456545771588) (lf 7674584203072756809742) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3449251)) (node (node (lf 237595) (lf 95667175669800) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 1062934733338279944) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 135251741769760) (lf 1007711) (lf 1007711)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 1269899) (lf 117657408553000) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 698139315498287116) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 891820483057057824) (lf 1810635) (lf 1810635))) (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 8265105198911463276568) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 108862053597216) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1062968272469459012) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365063) (lf 13087506460) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 9371909846634584522782) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 134153707413574) (lf 121510062301381) (lf 121510062301381)) (lf 140203773485231)) (node (node (lf 7822230220957885309074) (lf 1008911876090257472) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025331) (lf 139650057355316) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 972886380693209102) (lf 119311307530437) (lf 119311307530437)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 52229017165847) (lf 954873081829687368) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592311) (lf 698140415144149006) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 972868789983297572) (lf 15101305045) (lf 15101305045))) (node (node (lf 900799099506311300) (lf 10939924520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2751782921) (lf 10469310492) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 936838892849070116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315693637)) (node (node (lf 114908697059465) (lf 13087522846) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403519221903) (lf 13690830888) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027382927) (lf 738665108095631368) (lf 14027382927) (lf 14027382927)) (lf 16443547829)) (node (node (lf 84023517546404981246148614) (lf 14227767363) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437260579116744491030) (lf 112163071557696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 972885281584218132) (lf 1761367) (lf 1761367)) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 35736342749209) (lf 7895909108658213191704) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 747682760227078164) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 7674737337554715590692) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887652997285959254020) (lf 1335440) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 112160655638556) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 101166882185264) (lf 114912455614601) (lf 114912455614601)) (lf 16577847527)) (node (node (lf 12013723795) (lf 783720897659125804) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622121) (lf 112161729380396) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 1108015259832909832) (lf 53331750395977) (lf 53331750395977)) (lf 16443613405)) (node (node (lf 7896026205551489900690) (lf 783709907710230552) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 139651667968076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1098968479098503190) (lf 135804116066455) (lf 135804116066455)) (lf 3277089))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 29140078370853) (lf 6641602569237720039448) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 891797948437413910) (lf 581699) (lf 581699)) (node (lf 6510223393) (lf 1108015261846175782) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 7084333437505344225310) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 891820488761327684) (lf 1663115) (lf 1663115)) (lf 1071986469458493610)) (node (node (lf 86321931657363) (lf 11678277678) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 8265096203806836424750) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7674737324360576057356) (lf 1728595) (lf 1728595)) (lf 1040449)) (node (node (lf 101715094462601) (lf 10470162460) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 698140414741495816) (lf 516147) (lf 516147)) (node (lf 1008925627905638600) (lf 134151424737312) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127537679366701088780) (lf 918828891647868972) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 747682759690207244) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 118760543928352) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 711654505716105244) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 14496784416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 972891882009526342) (lf 1892547) (lf 1892547))) (node (node (lf 10671497359) (lf 783715955963707422) (lf 10671497359) (lf 10671497359)) (node (lf 61026049810447) (lf 900814488306286632) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 1071971070926241872) (lf 130305886822541) (lf 130305886822541)) (lf 1144045712696983726)) (node (node (lf 1237015) (lf 1144019866924638272) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 9371846809433940754486) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237829) (lf 101165002129428) (lf 121510599237829) (lf 121510599237829)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 86441664369572614550798358) (lf 13691387980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 792718756098211854) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7674638258362913259556) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 95668451541038) (lf 1138699) (lf 1138699)) (node (lf 3288670217) (lf 95667980976156) (lf 3288670217) (lf 3288670217)) (node (lf 40136939708425) (lf 134151425712164) (lf 40136939708425) (lf 40136939708425)) (lf 15906676933)) (node (node (lf 114910844559501) (lf 95668450738216) (lf 114910844559501) (lf 114910844559501)) (node (lf 131404458746023) (lf 1144037459110920232) (lf 131404458746023) (lf 131404458746023)) (node (lf 13624729743) (lf 891787497707929608) (lf 13624729743) (lf 13624729743)) (lf 140204310421687)) (node (node (lf 100615985504407) (lf 15033172003) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396149973036613654) (lf 123158187999296) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1540278906820018198) (lf 738672804677025814) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 53328528777241) (lf 7084261376612771282968) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 891797948303196180) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 1107994370990719012) (lf 15101321375) (lf 15101321375))) (node (node (lf 95117487743115) (lf 734172511369134104) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 117658213859356) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 118759068229680) (lf 119310502109321) (lf 119310502109321)) (lf 16577781927)) (node (node (lf 15944596496403) (lf 918841537910636588) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369129474381430824) (lf 139649520484396) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 184724396580936) (lf 738667307118886924) (lf 184724396580936) (lf 184724396580936)) (lf 16376365244)) (node (node (lf 1253401) (lf 1008889889079164952) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 9371954912317672259668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 972886381230080022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 95667712540696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 135250333319190) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 135254427172912) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046286980976582794) (lf 89620666974236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 8264961087021922041886) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 936856482887630916) (lf 51132727140421) (lf 51132727140421)) (lf 13429720636300764741676)) (node (node (lf 117108525670547) (lf 1008905279020490804) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 9371954891426951331886) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 792711602964267022) (lf 16309199059) (lf 16309199059)) (lf 3187075)) (node (node (lf 119307280490633) (lf 783713206245113886) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 792718755695558664) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 936839987327189024) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 121506572181645) (lf 954862086713409588) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581245) (lf 891797947766325260) (lf 1581245) (lf 1581245)) (node (lf 999920077649821850) (lf 16510550048) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035923583015338118) (lf 7895918118056491204636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 16375832608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 135255769677932) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 900806791724818462) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 918829986595848232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 16376332443) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662547)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 8265105215404137693238) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 6493992585651732906004) (lf 119311307415701) (lf 119311307415701)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 1144037460319125600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 891797947900542990) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 891813892295540772) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 109962102702152) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 9371765730346996776988) (lf 7181033515) (lf 7181033515)) (node (lf 5436416069) (lf 882796796832153638) (lf 5436416069) (lf 5436416069)) (lf 15369543845)) (node (node (lf 936845489248256140) (lf 109964249595944) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715651750) (lf 98967589650476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845455) (lf 972867688592605192) (lf 16040845455) (lf 16040845455)) (lf 135805189939383)) (node (node (lf 118209782161559) (lf 1144037459110920259) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 6125057705276382412822) (lf 119311441748119) (lf 119311441748119)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10625756950164884652056) (lf 8264852997332330070040) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171377) (lf 1071941933398343700) (lf 106115557171377) (lf 106115557171377)) (node (lf 2089183) (lf 1098992669294198820) (lf 2089183) (lf 2089183))) (node (node (lf 86321394720901) (lf 89620398538776) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 774706000279437342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972888033719779464) (lf 135251742646320) (lf 972888033719779464) (lf 972888033719779464)) (lf 598057)) (node (node (lf 46732801122323) (lf 11544059948) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783057) (lf 8264961095818015064110) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027432081) (lf 6125057699778824273932) (lf 14027432081) (lf 14027432081)) (lf 14093884496544365527102)) (node (node (lf 18143619751945) (lf 774704907478728732) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 139653010145376) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764553) (lf 792723697592205344) (lf 119311441764553) (lf 119311441764553)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 125905692565637) (lf 100065759117336) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 91267719807008) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844560) (lf 135253085061188) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 25840603750411) (lf 864780749122306076) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 105563719991326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 1062957274601717828) (lf 59928551661581) (lf 59928551661581)) (lf 15906676909)) (node (node (lf 99516071190661) (lf 963870381587324982) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 828752500919402510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3293443)) (node (node (lf 972861642219094152) (lf 1008893187614048286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 891797947497889800) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 101166881308704) (lf 1007709) (lf 1007709)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 990895282651873420) (lf 12214992950) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1071941932861472780) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 828753601907441700) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 85771571191836) (lf 110511187370117) (lf 110511187370117)) (node (lf 22542605918217) (lf 774704900767809564) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 792723704772952100) (lf 127008023060679) (lf 127008023060679)) (lf 1876069)) (node (node (lf 79724190736521) (lf 954849988058832926) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221931) (lf 12214255656) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040730827) (lf 135255769178220) (lf 16040730827) (lf 16040730827)) (lf 1108019665060905138)) (node (node (lf 30238650327047) (lf 13691805772) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759956) (lf 139650191573046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 7674584206371291693076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 6346382606463792283672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1071941932995690510) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 135252279590948) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 116557896908867) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 105563585773596) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1062940781927301158) (lf 114912455614661) (lf 114912455614661)) (lf 843815)) (node (node (lf 1543675923) (lf 1597480) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 105564659515436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 891813890416492552) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1112522164304265398)) (node (node (lf 118208171532423) (lf 702645114417414168) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 116561923440716) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 7305649325995941199894) (lf 119311441649815) (lf 119311441649815)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3539291) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 900803493189976088) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 747682760361295894) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510338129) (lf 972874287675736102) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479126669) (lf 900803493190197272) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 10603528222) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679563) (lf 14497022107) (lf 1679563) (lf 1679563)) (lf 15906726091)) (node (node (lf 46731190509573) (lf 864786790463569966) (lf 46731190509573) (lf 46731190509573)) (node (lf 864788446912544912) (lf 105564793733166) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 7674584201973245181964) (lf 114912724066449) (lf 114912724066449)) (lf 140204243140798)) (node (node (lf 1261025489527668744) (lf 900805697045331996) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105565532897432) (lf 130852286586990) (lf 105565532897432) (lf 105565532897432)) (node (lf 119311441666201) (lf 936838887815544864) (lf 119311441666201) (lf 119311441666201)) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682161262724) (lf 9371810764144247308312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 107756703186971) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 972886384317087812) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1215997189164187654) (lf 954848888547205148) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8707709976289488437388) (lf 112160789856286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 936857584546742342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826438324271)) (node (node (lf 117108525670533) (lf 918839882200670272) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387141674136125460) (lf 116560312827956) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 12544200348022960848916) (lf 972867688995258382) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3547567)) (node (node (lf 253979) (lf 105562780467240) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 1071941932593037320) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 107764488110112) (lf 1007699) (lf 1007699)) (lf 3408183))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 123154966773800) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 698140415009931276) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 118760409694240) (lf 1810587) (lf 1810587))) (node (node (lf 9740061028098481635332) (lf 3506547) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 108859906113568) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1071975471724216388) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387271) (lf 1144000075715338268) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060967) (lf 123155906297886) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 135253219041350) (lf 130306155323589) (lf 130306155323589)) (lf 17114718439)) (node (node (lf 7822230218758660702340) (lf 12886237248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 8265006136212335362102) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 1108015260235563022) (lf 134704738771155) (lf 134704738771155)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 34636831121423) (lf 1008916277358231624) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592303) (lf 85221680873486) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 8707610890496253411364) (lf 15101305037) (lf 15101305037))) (node (node (lf 900803497552822404) (lf 13087408168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786647049) (lf 7527046286976412385308) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 118758262923300) (lf 1646665) (lf 1646665)) (lf 7315693605)) (node (node (lf 114910844559503) (lf 1144001175226966046) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384971431) (lf 14227767336) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845521) (lf 747672307484590088) (lf 16040845521) (lf 16040845521)) (lf 16443416757)) (node (node (lf 87421443301523) (lf 1144030862041055299) (lf 87421443301523) (lf 87421443301523)) (node (lf 1396149973036711974) (lf 116561118134336) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1540282755446358086) (lf 972886381095862292) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793625) (lf 8264843990133075312664) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 792718756500865044) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 972886382169604132) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797112474035109892) (lf 1179715) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941055082509) (lf 9371864809538799108124) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 882802294390292528) (lf 119310502125705) (lf 119310502125705)) (lf 16040911047)) (node (node (lf 14161207443) (lf 878297596391964716) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 116559775957036) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791060552) (lf 6051171644292049518604) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16443613373)) (node (node (lf 7896026202252887867526) (lf 810731505474502680) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 8265105231896812109908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 972868789043773462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 29139809902597) (lf 7527046284777389129752) (lf 29139809902597) (lf 29139809902597)) (node (lf 614467) (lf 936833944711200790) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 882806693846089776) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 6346382602072256233604) (lf 1143997876692082712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 95668115193886) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 891820486613844036) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 99516071190675) (lf 13087653934) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717969971) (lf 116559910174766) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 972886380558991372) (lf 5839167571) (lf 5839167571)) (lf 8523620417)) (node (node (lf 119307280507017) (lf 1144000076923781148) (lf 119307280507017) (lf 119307280507017)) (node (lf 1007679) (lf 85221278220296) (lf 1007679) (lf 1007679)) (node (lf 8265118743802991411352) (lf 135250936365088) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 85837127663781805736280084) (lf 11543904300) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559221) (lf 792718755963994124) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 135253218344992) (lf 1728715) (lf 1728715))) (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 127005875364007) (lf 6715326497336932417564) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 14496522272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1108015263993659462) (lf 1892515) (lf 1892515))) (node (node (lf 11745239183) (lf 819741998096760862) (lf 11745239183) (lf 11745239183)) (node (lf 34637770711055) (lf 918828887084204072) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 135253890130000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1990771)) (node (node (lf 17044108140563) (lf 918844286085726280) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702859493557) (lf 112162400469046) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 882786895388737556) (lf 134705007239381) (lf 134705007239381)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 86441664369572614550798350) (lf 14228258900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 101165472792590) (lf 8523341879) (lf 8523341879)) (node (lf 1810645) (lf 972874287541518372) (lf 1810645) (lf 1810645))) (node (node (lf 1006739467) (lf 107214061830190) (lf 1006739467) (lf 1006739467)) (node (lf 10920688686960707141640) (lf 8264952078723155656732) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5436416071) (lf 135250937339940) (lf 5436416071) (lf 5436416071)) (lf 15906676901)) (node (node (lf 114910844559497) (lf 107215269134376) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403384938639) (lf 17046683688) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845511) (lf 135249057284104) (lf 16040845511) (lf 16040845511)) (lf 140204310323415)) (node (node (lf 118208171548823) (lf 15033720928) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 9371954901322555981888) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996332616565440534) (lf 101165136347158) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293661) (lf 7379409281792660979736) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477601) (lf 936833944576983060) (lf 4362477601) (lf 4362477601)) (node (lf 1827031) (lf 972891879727824932) (lf 1827031) (lf 1827031))) (node (node (lf 112709673787531) (lf 878287699444989976) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 123155772080156) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 1062946279485440048) (lf 119311039013001) (lf 119311039013001)) (lf 15503777959)) (node (node (lf 29138736029715) (lf 954857684640227372) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474381414440) (lf 7527082325669036064814) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1513262256791060552) (lf 792710503452639244) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 15839494332)) (node (node (lf 18143619768341) (lf 10201727000) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 135254426959894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 98966247473176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 90170355646496) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 1108015262517264432) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7527046286980775231620) (lf 107212853018652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 100066161770526) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 118760409694235) (lf 59928820162629) (lf 59928820162629)) (lf 15906726093)) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 139649654702126) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 135249459937294) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 119309428007061) (lf 864777999537930270) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 101165472743432) (lf 1548467) (lf 1548467)) (node (lf 1008925627771322520) (lf 118758396182560) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 846763051944411276) (lf 1008905282241953844) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 936833944040112140) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 135255768793120) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 8264852999531353325596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 16510050336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1108016366055440492) (lf 1990851) (lf 1990851))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 10671480967) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 11677319208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1071986464089030764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662515)) (node (node (lf 47832447000599) (lf 954875276826345539) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 828752501322055700) (lf 134704738771093) (lf 134704738771093)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3440973) (lf 2483134469) (lf 2483134469)) (node (lf 999886538786652302) (lf 17046831230) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 936833944174329870) (lf 12953575607) (lf 12953575607)) (node (lf 1810589) (lf 936849888569327652) (lf 1810589) (lf 1810589))) (node (node (lf 13624254603) (lf 109964250185800) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 7379562406379015110684) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 891803996086911014) (lf 44535120437257) (lf 44535120437257)) (lf 1892455)) (node (node (lf 936845489248256136) (lf 112161125400616) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781442908838841073806) (lf 100067101294636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159878) (lf 828753600028393480) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1144050111280365782)) (node (node (lf 100615985488019) (lf 17046986878) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 117661166649416) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 6493992586751244533782) (lf 122610110881991) (lf 122610110881991)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 85222217744406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 1107999868548939812) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743109) (lf 107212584583192) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 783713199668396062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 972891882211819656) (lf 107764488822852) (lf 972891882211819656) (lf 972891882211819656)) (lf 1621351947657871400)) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 100067235512366) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 828752500785184780) (lf 15101206729) (lf 15101206729)) (lf 140204310388927)) (node (node (lf 10330320810210796666888) (lf 783712106733486108) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 105565532897460) (lf 96767426125872) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441764505) (lf 101166075904032) (lf 119311441764505) (lf 119311441764505)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 810742502000967812) (lf 7527136356769936703512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 96767425511456) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 16510550200) (lf 843877) (lf 843877))) (node (node (lf 25840603750407) (lf 864776894858919964) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 9371810767442782191646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 1071964473856475204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906480301)) (node (node (lf 117108257235077) (lf 1008906378532118582) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 109963242962996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 7231862345302922264590) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 972878684850651272) (lf 10604380190) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 936833943771676680) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 118759067353120) (lf 778323) (lf 778323)) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 8117414155484147122316) (lf 1008911879311720512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548461) (lf 134150821609484) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 7231871364596804927524) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 107212853870620) (lf 110511187435657) (lf 110511187435657)) (node (lf 2751782949) (lf 783712100156768284) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497927) (lf 101166076878884) (lf 118210990497927) (lf 118210990497927)) (lf 893029)) (node (node (lf 97316511015053) (lf 963857187447791646) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155303) (lf 918844280247222312) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 135255768916076) (lf 14027415695) (lf 14027415695)) (lf 16443662549)) (node (node (lf 47832447049751) (lf 1144026463994478659) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 8265042170506912530496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 972867689397911572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 18144022470681) (lf 7084252369413516525592) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819292335) (lf 135250333253646) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 7305793448880598712356) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 117657408553027) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 9371810766343270563868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 1071947981182058534) (lf 119310502125765) (lf 119310502125765)) (lf 7449927751)) (node (node (lf 10134659219) (lf 139646432993320) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 7527172396562072010796) (lf 1450033) (lf 1450033)) (node (lf 1071978771065127054) (lf 135252279361544) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1144050110474928310)) (node (node (lf 118209782210711) (lf 711652313672171544) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 9371900864724097204300) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 7674584207470803320854) (lf 135804250415255) (lf 135804250415255)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 918817891967893528) (lf 1400995) (lf 1400995)) (node (lf 106115624272048) (lf 792718756635082774) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332689952801) (lf 135252279607334) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 918841536568459288) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 6420241643651337650206) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 129754721378412) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 46732801187861) (lf 900815593925050414) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995960976) (lf 9371810776238875213870) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 972867688861040652) (lf 123709085556881) (lf 123709085556881)) (lf 140203706269886)) (node (node (lf 84122774184073) (lf 918820095554846748) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532881048) (lf 698134917183275016) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622493337) (lf 118758261948448) (lf 123709622493337) (lf 123709622493337)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 107762541953056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1098987173883461700) (lf 1892581) (lf 1892581))) (node (node (lf 1215997190170861574) (lf 1008895937198424092) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 116558836432926) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 118760544624710) (lf 114912724082885) (lf 114912724082885)) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 918841539252813888) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674136010772) (lf 8265105214304626065460) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1531274456545771540) (lf 8707601871202370748430) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3383707)) (node (node (lf 1286299) (lf 109960827043880) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 134150821576712) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 114361557975072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p29574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fa27a5c287069a1f467a587d08f43223c3d04ffd88d601347fe500b8b2e3952804c5bf077a07121c6c3950b2e1ca21c1c38d070610027eacfd50119401e26e853ca00b1b6437650038e361002800c13d03493ffe346868f00513ff6286848c9ff7394c7fcc6bf1ecd3fde18d82dd01720afa7fac6291f353fce02f8f6690cf2244433867c9fe31be43a38f229fdf166c1ca87289fdb36747f5c1d51bb93fa64138f6881231b6c37c408f811e00040484fe787760a5a77dc463006611fa0f0c1e11df53f6e3898fda9fcb1b0c7a34fe38f621eea7f0c2bd08013f7e29981369ea33d4440d4fdb8e5215dc2c98fda9fbb096436182889fb711fc7204fd984ba0a5a7ebc305050d3f563c4880f105e3da27e9cfb71ca93f460f880a89ed73dac4478fcf90da1b5a7e6c4490cb208e2174c00f003e1ac42c9848e85b70ba416d84009f973b7c4134fc99caa3f1e007801b1f8b165c1ca81869f871cec39e86c51e253f063b688188b731a4438645b58b7216d430a4fbf9e7221b27a0c307050d173e23684c11e8117362e686090b9d3ef62eb856b0b953eee38986b10d353ee62f784990bd13ede35885931e853abe2358eae9f6b074c6ee4fb3806200b46ae41a388ca125c0d18f9d10553ec642f87869f5f079c03780a687971b2c03984a487930f241fa83ca9f5b010408e8f769f57018411181a29f3f09647cf4fa984b20c1414380f91f4f1f547d2c88b0f313e8e2de84a49f43004c00781c09f3f1af403382889f3b22043d24f9b8ab63c8276ec07f1db93e660b986310b413e5e32486709dc7111c7714f9588861d720e4c0410142006407541c58392006c0e24f9384b6012c13b4eb589ba14e2069c02101a63ad27c8c66f099e19c23f1c8850fc53e3e35a827e9f1b044c01442998882111414c4f8b887e0f0a7c4c69900513e1e09f81c29f0b19fc340870c9f07203c43a4f818876116a7bfc76d10d909ae12b8037059e09aa7bec13f030d3dee059811a9ef3193c30a4f77816603aa39fc7130e511cee39d868b0e7d19d621d845c828f08040a386148ce719d430086729eeb22643ffc88d0ffd04662228118843b07fc10e4f73816603a27b8c20503fe03a27b7c56d0e3927364df89bd048627327a3c05f1e8d3db621c84568edb1db47b5c8251ecd3da63618f6788ca12527b2c60d0a713d8e1b484009ec30e7c1ef4f5f87e60ffc1794f5d80a2060a7adc25d0d921a6a7acceab0f013d5e364807105293d5605380a900da04d27a9c08b0f931f247a8c8910f051fb644587ec9e9f1b5c1438f4d9d5621b27a5c88f0fd13d2679c883c9e8f119424a808b104a223c3c04f4580da14e2423c88d108d3d0e23584cd1e83011c2474f3f9442279412089f693e3088c4f84f3d8d361c6430a4f3b88c611f279cc88f10493cde79b82a90546374a79bcdd5053e37a279ac6070c261442799c25704d53cc603680730a713cbe11189e89e5b01dc795c07f0a713ca623186a1096a11f2793c78f0f953c9626e85109e470b742004f218c9219b238ac7150c293c7e393874c9e3b04fc0c140f18cb211243af40ed81da00440784eb188823ac278dc6510e661d7278cc1fd085a064c1164f178e461c7c34d4239840208e278ac43d0c961d7436284150c521d3c36d818a9e27192c788c43d0ebd3c3e2d58f0d8ef61ef2785c6330e9d118627186550e061d7c1fb86e483171d343a787130d561a6a0c2c1850026062a22fc25b008a1acc1c9827c815711841f6845e815302ac00780a89e1301442454771801a1dc43b74501816e140407547ab911a1eaa783c4470ec13c16351826a9e07097478147cf88da1f3a781c3b9052d3c06221875a9dff1c4c1de873c9dfb0dc420043c586d20f1277dc13f038d3be6235825b00a600a277bc62d0c2921ee447887a9deb30f430a4ef38d6a014c246482190be2082778c8910f913bbe389873c8f9f16f426184a48ef31de43e740bb840a02ea776c31f063210020b1c16308fd1ee62928523067105de0bb87b89dd71abc37c4ee98d9a0a5a773c25d05313b9609f81c082fb107410d4177912a21820b6c17d02da00a20b4c16902ee00a211dcccb0a4a332210dc6310435046632b8201023208ea76cc1ff1db13b8e32a870b0ebd3b8612e86cf05313b5e209845c90f320743c7c88b0f1d207e20a845c8f3f07fc76b416382c6207c440879e8ff3222c43c477d8efa1fe276fc89110353b7636782968013002400086a50dda11f443c888b1039213644a884c90cb1ec443147df91261f7a429c86510a51dee3bd88509db7214c43288029d9f07fc7674ed98c6a3b5e209821c9dab208442f87cc9d3b18d474e4ed38fea22343d94ecf8c6e3b3a768c81b112221ba767c42104393b361ea8ea09d97038c10e4ec984be09842004ec7856e0be2762c29f1bcd3b0e40987b191261ec20a3c14704711fce44987f2916f11bc2388614916b22dc45a80289d83159c2bf4ebf8ace16aa75ec3811d713aee1b48eb9856e105c2004eb7883205c474d477f8efe21342d54eb5843a086420c81869d670d941d44eb1840206b411c4eaf8d62123a756c7c71d57223c3e847e7910a1f9a3f2c8950fc93aa609f80289d4f080411d4ea590223a8e44a87b88f7f21943df4ea1881e115a74fc41705e93a760ff80e5083a087210dc1ff02e6086a74dc1ff0435) (q (ReplayFast.packedGroup 6 0x29827a7d03b000a07c453a4163800a393c76e8e41007a1a8403781f108ca16947a783a107b60f740e38e5706ea04ec3898fc30bd215dc0b14f4f800a393c0f8903b14e93ba61838f4e85130a2424b4edd808e13347d746d19c6e001403886d09a671aec7bf482582520b6c0e447a584ba0f04774429984ba0a6411a42899f7e1b5a119c60f0ba100166998e37000a017c8298e44800b0a246998e37054a388c76e80051c9d078617f80fc800b3fac6ce8e450d76119469984b303c2169424b882911161e6414482a51c46097471b82331c5a07bc0028dbf077201ec772829104420bfc19080ff1af500166998fb51c8a1aec2328d33096607842d28497105622043d28825111e1e0414482a51c463f2403b8d7b011200147d14fc99c8a1aec2328d33096607842d28497105622043d2882911161e6414482a51c4609741198e2d1f92000c00281a507420a4417f832101fa35ea7f5cd33005e3fac7e4ce450d76119469984b303c216947f384969f473eac6ee41e19a6639142598289054a388c12e8e37046638b47d183b900f607841488d9d1ff600bc4128829111e222c3c087991f9207340444fc9846638b46998289054a388c03d825d1c6e0ee414883211af60bfc0e2822101fd3e8e7278dbf1fda367471b8fa303de3f2281bc25d052e0a541d78eec81a718d40694fed9a66391401781d11cae34cc2598289054a388c12e8e37046638b41dd86cd05263fec7f3c825111e1e040444fa39a660a241528e231c6e1b4672b848f84ba3f9a144cd330f0e129c25c84b31c823914727846b0512015c02e805b1c4636fc3678fa2851334cc3c384b91c8211ac72784a705121654028848f0d623952144cd330f0e12e4720846b1c9e12cc72284a7051216f403e9056851334cc6ce802f0f0e393c2598e451b7e074481b8d330f0e12e472084b31c8a129c3688e5708d61b2c252807900fe35ec711887704b20a2414383a106224164729484591262112761cec308a11e1e3c38e4e9f3f1b341dd8eee8f0f1e1c81b90388f0f40e46998e3720a6395c3c390391f3e36fc03e8e371a660ef47f6905a8f0f40e43c3905d10be388c3eb82590d7a40f4144447f88c611fa7cfcd331f3e3ed482d4f9fa0721e1c42f87d720ba388c7cf903d9cae0e84365903ca0bb38dc81c8edd84ba3b741dd8e56a0b7023c699505584b20a2281cd055092a36fc6998e4520aa16947da90389fef1b7c7fb50398d761194699805f2072125a82ace571c6e41541de90591c6e40241de80f10e753fb60f08feca0ab39146df8d331f6a415471b8d3300be0234019802f1c8236747f78e54a0b31b1481e4ffb86463fea82acd3300be1e244079051905e411635d8f669e830974828487584b23d02119c2331c9e40dc71b8d3310ea12e472084a71c9e41146ce8feb1a66393c43a84a70972390471b90451b3a00bc119905308da0ab4043878710be1f5c82a9057894a1b2c72b505580fe01e4711904f1af541162ca81ef0bd521d61198e4f206e34cc8228d9d1c6e00bc7f58874a0a70174829825d1c4521d61198e4f1a660ab482a88d520a6395c1568875011941561198e4f1a660ab40f48dbf00b6023c72b88758d9621d4711825d07763b72826c5a710a317fc428888d10b541161198e4f206e393c71b81ef046634cc8228fb51b7e01f409f81c720770ef472b48758d7a0ab43c48787101e217c43a87d7209a40ea822ce4f1c6e07bc1198d33055a2354822905380ba016c7118dbf20a30ee476e50459a6608cc7278e3703de0ab452e84bf1c820cfc8228e570d96413409b89c0a09f1af47eb504d80f211b425284bf0a66390472990498d42411e35c86d6846708cc727503b9fae35ea119cd331c8a017c25986bb08ca08cc2d2849720763ed46df84958b7e395a119ce372092388c72284951a66411c6df904d1fda411c6df8e372092388c72284951a6604fc11984d30b2a01440c383951ca908ce02f84b3055a17ac2ca82331c8200cc045504d89660ab4047823380be1aec156833f0f0e217c3eb8fdd1fae395c1d08d7b20120f6c1ee82332097103c22e50479c8a34cc7da90469fdf1c4c3588feea093391424a8d3300be12cc35d8465055a097471b90490b4a125c416885f0fde412c6df807b07720f74148844d05fe0d32825ce450d76119469984b300be41242d284971f6a40ea7f3c6cd1fcd412671b8e570d9a0eec81e44959a66017c25986bb08ca073424a504780be12cc35d8465092b40ec24a504580660ab4821c87310be1e1c0454f838f123e0c36b50419f061e2281fc70b1e0d40f67778e54a07712cc1569039904a223c3c0808ea06f16ec72b502f83d640ba43bcf59010d16262c486148a6314c430a45c588da01f42e284a48c17224443b453f89ba185229dc53b0c1614fa81ac22103851e56447879490ff222c43f503385961a9427a90048fa31f441a5500983d240227a5c2591e9540c60f6902f8086029a816c64b0ce140ae16584f5019140a600581a0a04f043c0544807912a201c1f55025887a1172811d00b1e8639027ebc25905423f5a810d00f1ff119de33b8f66a03f07b402180a2a03b097476e501b9f4e03f280cc0430141405e6ce81cf1bb94056235848ea02701ac09481231aba35ec057831120233d9c807c0fd1f4a20a2806c63104313fa640d889100d6) (ReplayFast.packedGroup 6 0x27d2809ce1d054638a243cc8791e113eee7dd8f08871f0e3c7b3491581f62454806cfa50019402e01c86bb1e123f2c24b4ffd80723c2435d8fc09ff7352c6de8dbb0d76019401c8fc11e113fe61918d9c9fef210440e487990f2031a7f8c4b51c853fb66a58dad041236227f5c06304b2362c6a68dad027a00d405787709fbb393c09a4fdb8d5a058a757c59b1d5d3da61118dde9c7b196411e431f83e235d218cc0051c7a3da205dc25d008e11ac7a1848b0cfe0a547ec831f06320f1c1b7802909c202ea7ebcca30c293da672981f11ed138f61e58e3d03e239627e9c657046d3f266da82231ba53f1e6dc82231bad3f162788f3a8cef19dc79d4fbb8ed620622ccc59901f53d3e71082a31c55222e7a7801300de222c7dac1e503ce38e27d4ced11f1d3d367a68f8e9f4f3e3c350803d10de3b7c23f4e499af2388471586bd1f463aac43686d71f1e1a7c71f832d1c913d3e7d78f4e9f47018c18286bd050d3e3e35086d69eff1b1c2524f69895e38d27abc6bb1ece3d242a64f4f80de38e478dc1e5014d3c560318305050e3e9c07f4f0989e23ca2782c0651d953c0e7288d7a9de7139c27884f31c7e3924356848c94f31aec53c4ee98c12183c29c4ee1819600a2765cd7b0d860c147284ebb8c9a3a9a72bc0af0622395607e8fa7050d394e2578e469ca320bc01382869c9f14ec722c3231c831b2414a4a799ece291e4148841112b15342f6c65b0bd9224e2f585ed0c4a3e5a448c65708923a9a447ca7914aa0904523488d9492093c53d488b8386071c22086571d4d222643f8700910f1b3c25248858d563fc229fc4c10a7d22060318fa885131af4144429984020a62012c46b0049068e02081a288ab01b422a486b83de3f12434c059209d217e02e8fd690bb11ac7dd485b84ae3c1240bcf151e25083e0fd820e845307f4114422f83fa08ba407c6351d9509be12b826e84db095c136421183f60842109c1fb0425082e0fd820a841b07ec106447b88c611ea240c463090108c60fe8230845b07f4116422b83fa08aa145c2590515125e2328496850f0964143428584b20a123aac7410ea9201640b88048f83205c3e047b7902e1eda3d6c8170f591dde40787768f13203c3c4477590be1dd2416c85f10591e6e42f879a8f27217c3c94839910a20e23fac88d0fe9202e449880a8ee7224c3b94835912620d2406c89510191fee44a87fa8f8b22043e244db9116136a420c88b10811f0e44587c28f1b22443c6476b911e1daa388c8890e21216644387108cfb21ac33e485790d219f22ffc85d0bfd20c642d85fe901b215c2ff480b90b217fa26dc83109b50fae40583ea901320341f5477390120faa006c77300191dae3b5800c8eeb1dd400647778eee003271bc1ff201938b60328ff89c4707bc7e34ddd80d63f721e5c46d079536fe12d8f8e9b3b09747ab426b8d4e09aa6bdc06b1ed135762358f08994b01ec78147cf80fa1f3a0a4c20302910afe12f82be852b097414a429384ba0a4a10bc1ff042d08660ff8218843f07fc10f427f84b609fa13ec25b04f909e612d827884f7096c13d429184ba0a42245c46b091512462358490894b11b4252437384c20dca2bac4710ae909de12d8276846f080411b423d840208f211ac20104691236235848c891311ac24447a580f61e92530c655207d171636585c4904b097c7fb481b88863c6a3ecc07f1dc11b462358ef2804b14242464005800a3914012806b0da2388a3cec56b0b8d1e660d380288b331e5440c41a382520282002c0050346393a17ec07104ba0c8414a42f785ee0fc417e453f808e11b435885cf091a16642c5853e88ab048c050438d8246046a18ec1231fa1068e0d18e5685130a8c53041a3898e11b42dd83ca804b393c71b81a3004a073472b85bf077a402439d83dd0cb2416478841a3804a36fc80b8e4f034638b401281cd1c6e395c8058e550e260e541c683df030a1aac22a86370e9d068e0028e45051212ac0d18e4e851336fc3688e2305120c7472742899c8a0a8c01286bb08ca414440787d91fba065c144476f8c02181429c432d8d5a3ff2193c43f1d750a5e038825d1eae1b24193832d052d00960128e4e82c301c4247402582c238dc72b80251ca911f61118a4a804f203c3ec4025800a07b40218597072a1c4c7e28185071a009c01284210c6e19fc340818a876f02bc07d4297852e0ece1d78400871f20a4445879901f50c76002869d0d42408a18dc209018d058672280051c9e058425581a39fa639020b1c4dd0a29058671b8e4f0da2388c6ce8e4502c636fc72a813d000a07c435d8ca51dd20a8c716816107420a0c1ed83dd1cae0e3c1c284530802377418e8e530766068c11190131af60c6c4e243b3874216940cf873b01e2295a18ec31d14d9058600281f11cae29d41d983b704b200147db8e411cae00f435081f10d7611940b08f67104e224440d847d1fb635743558e5082c304f401e86a10d7611940028ca506ea3d9c413889110361dbc3ce847d001a058427380c1104935760028ca509ce13d4412c8251ab93ba60028fb7092a3902530c2591dd1125635086bb1ed5058e72a8d9d000a393c76e8e41007a1a840f886bb08ca32940b18497104e224440d847d09ce3d3c1d083db07ba103c1c28495054638b42298ddd104a357410b8e57041216fc5224495892a))) (q (q (ReplayFast.packedGroup 6 0x19947ab45ed8c1a184c29c45999f9638b22a6c3090e01151e0388e4e88f7166c248413b801604ec71a81611c990c7e37180b5816a0afa09dc00b0322131c72c40ff8f2e13c41db400b801635c40c880ff1afa04ec6bc84a71ae613346bb86c30546222c7c7413b898e35f2005c13b000a002c0c8831f00ca129c35d8f67104e20a476f8fa51082153432d8e25099a387c35085e90aee11fc001803d01f6364c1108b211f910c7e0c884a702760c7c1518f04863f0644253813b000a03fc6ea8d7b1052068642081a086330c1403180af09e203f43ca883d0a9504ee0c88d6101fe06442538a4708e604ec7a78e2b05171af444a413b894e131c71782a311b9002e0c8813b1f6a002a09dc13b1ac2064209dc13b03ca07c407f8e2f1bbe370435e82a31e2904ee07f8191094e404c2f6901300c6129c5238e3908e6131c71586bd0632403207fc0ff1ae2064425380051afa131c2668d791aee0c7c449828b0d4204ec6bd428b8252139c27781c905d635fa09dc8291082209c76f847b0a8e15dc32d85e881ff064425380050276355c032800b01fe38947e486bb099a3d9c70f88271052166476f8fa51aaa03ec09480031e52139c27781c905d6389a07fc191094e35ec41488411056064426684a7000a35ec41488411f4a209c76f8065149e1a843cb80ff0252352c4c98d4c81ff064425380051af6209c76f849300ca20a47d28841099a293c350846511120a2c07f80430142388c6f289938446264a07fcedf000a1e5c6ad822301fe03ec7f882ff0006073c7948d491b2a13bc6d04d5b9dbe3fac6c5803d1e52139c2778d9e85173fec02081a300360a2c01e8d8910d63712145c28b1ab313bc79448899af620a47d288271dbe01944448fc701fe03ec17f80031e5236542778e3a949f06846ec482b894e00146ef81a18cca1532005c00b1c4a07c470e400b813e073403284a71af620a44158fa51f3a002c0f681f11b723f1c6cb80ff027a0682005c1cd1bbe370411180fb01fe002c0d0c1a10506293a6abc13b032200145238d6100c6355c6ac84c71b7a376c11180050b32356c020812903463fc400d8e35039e366c4358e4a9ab3377c7238dc1044601cc0d185991abd355e0c88d57098e07c471a4d578322027c09d80051bbe37041118fd30ce6405a53ccf29076f3fdc2a5413b8322129c002806f1f6a068c53c8065076e04ec7fe8d5482770644249847309a20194002846500de068c25386c31af6209c414882f1dbe3e94420802702761a844c9c0fb000611fc2bb89930bd10ede1db8e25099a387a1dbc06508ca01bc0d184a704b21b0c6bd8827105220bc7d280271aae13346ac813b076d355e6ab8e3894f329e46b0ce21098e389253cca471f6a01bc12c806314f2131c6b04a7980c6096453c8d5e948f36b42638a469b5b391c2608e428a9335ec7a485489b3f378417581c89a8f0bfc1ad431b807a02bc278831a9127224c6a34d99888610026cac2eb06b50a2e0948dbb1b863ca417584e7039104ee76f806304b208840e181c51f0e04ec1d0828b01ea1dc46ca8d59007a35226cac797006a36622ccc0af0b321e5a6b0ca791ab5355e03781e50346357c05780fb0442070c7c3813b1b3e00d43bb4b2180de3e1a58dc3b1038d29e623180af0f2e00e453c881895f320343d74a798f2a1dac07d813b2069293e7e989e8948f133471f48dd8d7a38bc72188959e9a3e8a449cfe90f2d222e43688799e7235ea18cc7d71d5620b44368d7b1f1e38fa0c8c19100e20c6405480a7008221e2444cd571ffa38ca43cc8871fb91e5e01c8f088bdb01947658e28871f0a243ea8679111106460c88d7111260c64002838f1af235ec4148841112a35f21e5c59520290e3e1e58d8083230014445889303220e3c6db8061063202a409a87970082392479b9013014e21e411181cf0bda29e471245ed80c235ec4148fa501fe0c146ca8e2f1c4638c21c7c319015204a40c888931116001446e80610bda291c7e48d550d7602bc1c74a47800a222c18c8893032202a446e81290bda21e40308d7b10523e945238a4f01f602bc6a68d5f039e35248178e231ac1293e4498195176d291e0308fc701f602bc6ab487990f2088c7e48ddf148e35ea4c9c65b0a9917b60308ddb1ab6088c057887901f6073c3ca8d9b1c8e20f40218ef30bda152246ec319015204a40c88893111600146de8db51b5a352c0328d7b015e20a47d2884101f629fc123854c90f33f4c527419191260c64445800500e63dfc053802b008e010402181908f2f2c6c81e8ad883233f4c43c80610f2e237457c8917032224540578d4d039e352246ec06104463f240c781951a9a376412c8993015e3eea3cbc06111ba293c1118fc91a9a378c7f580af06221e5c07e4ad994ba2c840ca8ad890f336ec6a58fed015e13c443c4b1b94ba2c840cb8b1aa01b0c141434e53a01a03f2449c3191126394a7f8cfd3137d3c561118f149cab0c1472a4f6980e2029a729c319000a394c7f8804700e6029a18ccf6903e235d47b48319111607c47e39050a0a708d42208445052141467e98afaa09f104c74d503f887608d272cce3902c239626dbcdb71b6939267a78e489b6f018c6de8db705463b2a81ec441046940ee1b581489ed3222c18c8d7d1fa637047b48afaa07301c40525023943a067c51850178cca) (ReplayFast.packedGroup 6 0x396c6c4801b00fe01ec03b8e8f1ba2361c0e880af1c5a36ac41383910f1a09dc0c082c1040e03126c4cd77206e19fc13e827b07020b647768401076a0a426b0c0bb1a8a34746b08e8f054a0ab41558e651cf239bc72d8d8180fe1b3c81b8d7785c60e2c13b4d738d9e0a526b0c0bb1a8a34744498d87054a0ab41558e651cf239bc72d807706420a4414a83af076a19fc4f9c27d04f60e2c16c8400912700b407c48798d7e017c0168fe71ecd0c6605d8d4506320aac72d40f980b203e233bc1d31c2d0c6605d8d451cf20c641528e64863302ec6a28d1d05da0ab473742ed85da0b9413d8f930cfe1a041c090371dda006414982bf076a100207ccfe71c5902ee68e80bb1cde3a5473c81f101f2010418c8677098e133c15482a31cb6399403880a1023a224c176c38b05d919de18c80f900823a5473c81f1017639bc05380710546399218cce9501f20c647478073008239e40f88d7286331aec07c8e951cf207c405d8e6f1ac20c64038806d1cca361c7d18eab10da0bdc74984cf025602a218cc0f900823a5473c81f1014e358474a84a7099e13347498e8b05ee35dc43c886c85ef12bc36b40f985ee37446b48e951cf207c405d8e6f06323a4c26780a9024a361c70b80af044603e403980711d1e399436182a3110103e618c8e931d2a39e40f884cf0152385c0928d8705ee37446b480bb1cde40bc0538dab008a073c07c8e5a863302ec2a18e951cf207c418c8047099a3d5218cc0bb1cde35a417b8dd11d16118c01c84f10cee27cc6c380af00c2360403980711d1e399425483189b030bdc6e88d691d2a39e40f880bb1cde40bc0538dab008a04f472d8257058e1dac3c580c893e73a5473c81f105ee374405d806d205e029c70b8dab008a073c4f98e5a8cef3a5425384c71d1e01a433b42f79ad23a5476e8e8b05ee129c26780ff1d250bde6b48e951dba3a2c01c806f1cf207c405d8e6f205e02a47d78dab008a396c17b82a9058e1aa46ba87cb0f1e360474981251b0e385c0578209018936062a184f10a262c3a6bfc4f1163d35f679d8ed10dad21e643c8e649aef12d42c48d6900823e3c4368f391d2a01c47b3806900ca37446c381e7023a02826bac037058e3cca6b0ce950d4235d26afc8471061356e359827c9aaf0da421f83c69aab18042e54d49882e3b1a0a4c1a902912c86151830516251f160378f1a8f233bc443786d68cf73d0473c42538ad63de207cc223015e0b1c01b806104ae04f410480c50f161e443c987950ed61f143e680f90cf6094c1a28f32949f01843ca87a1205203e24f9c5431d16098c7378d6905ee144c16384f114cd27c644586d6922b018c18286bd1e950bb617682768a8f010405243278a123a4a0e4cfd9052a09f4193827a831f063c3b540bb9d2a151c25380bb025e358205dc547094e07247328071149e361c7498e950176029405480470082079c74585131ad2385c6e8905309e2088c4f940bb8a8e04a405d84b51d1502ee74a8547094e07247328071149e011c76e80a703e212bc05d8e8f0bae221a2a3c1c91cca3fe474b8071149e361c48a8e8f00ca38b441388291dbe3e9442085471ad202bc4f88e9301fa0bfc14a867f0f2e152c74584e7008e355424649f1839239940388a4f1b0e04bc74a84cf0152079c70b905313e237422a3c1c91cca01c40208129014a35242a349178d6a09ea2a3c915149e07242a38e64922b07247328071122a35a402081291642029248aca4f1b0e07247328d5f1b5600d405780711c2e3a5426388870b7a3f4c6e88061027a088c48b89148393072474a4a4185ca09ea0e4cd5b1abe36ac52084cd098e133c7458e8f1d2600f46bd88271dbe3bc4794879709ce35a40948d771aae07226bcc26d1cb535de16082e51cb60a7c42d4a419ab6357c6d58d61025e04a47498e171ad239e40f88a41039e37447d78edd008a3a2c2898e5b09e20a7c58f4a419b56385c6b4820914ba290414f82171cb6107420c804504ed356e2538d771d2604bc6ad4d779d2a12d46bace8b1f6e3a626afc0431d2a07b46af8e8f00e635ce26380a69abf3a545278d8700ca357c09781291d26385c6b484af1aea39947fc8d731c5a3a5a6bace951abe04bc74984af149e361c0948d691c2e01946bd8d73815e209c4148edf1f4a03ec1118dd11dba1e5c7454d5f9d2a357c73c8e231d31357e74a81ed2031293e091806d1cf2293c6af80a0949f35cc7328a4f008a0a7c72d4d739cf2048c036832105220ee41da8d5f0142004408d8d718cae08e26adcd5b0151357e0f88e94949f048c0368e95149e3a2c02384cd0149293e74a81231abe358425384c7099e3a3c74986bb149d35867e88e789abf11546adce951aaf07c473c4d55899a3a526a6c171083218d474d4d4b807e1a8c36b886f1dbe3bc479d8f3309ce0b047d64d49899e3a52590c4c71d29293e02085891ad1291e25384bf1f1e3a2a302c6bd054a0a1a28cc7fd0751144e28986050a31264e361806b060e3c0a46ec6010a6d225619786c91dcd16461978e408b133ea43cb413b8b221622005c00b027635d40b08d8091270a5c29d483f87a6115a41ec40105c30b8405ac6df016919de2a5883f107a3b7c79c8676911301947168309201d20ae1b4839883230dc47b7413b801606440b0813b1bcd06466eb813b832204ec00284a700ca)) (q (ReplayFast.packedGroup 6 0xa940178d8700b219dc0458fb110e63e3c74586d70d3a1a8c72d8dbd1d31153635a854c8b573b6c2d54e279af63a3a70fc6531d4d3796007827c9ba304dc076447d8e2e0dca0f0c0bb1a8a361c0f08e6f027e1b24156867708fa073404787811c2e387c14a8fd905fe0e845278de51ba1293e1118a4e9c431ad402981c89c3f19dc05d8d4503c239bc1568d8708fa073404787811e72016403f90451d1d11f609f86c91bca02ec6a281e11cde0ab423e8dab1ba20744531447d827e1b2423e8de580f63f641dc8e7888fb11f474c46778176351425986771d1d11f623e83951cf111f66c381e11cde358472d8de508fa061c2cb8e949bcb02ec6a282ad009201446b48e8b1bc612e43e68fb11b3511f600d8dd1017635140f08e6f055a04fc3648d871c2e0a640e9847c8917013424543cb897e0f2a33bc13f017619dc6a24de38d4635d26f0c6b500a612426efc7ed0695376e35d84b300620bb635185b083c30bb40f049f38dc60afa176c13f06461b2414982ed027e0c8c3648295001e0a4c05d8d451a3a0aac73c8e5b076a0ebc4f942ed8d021c3432a8f9483c304fc6c380bb1a8a078417684bb09663a4c2918e8e85db02ec6a280591b3635a41768e5b0062022a176cd1d00960bb233dc033011919de25d83198a463a4a0f0c0bb1a8a361c02c81e0842b1a44340872883c302ec6a287811e7204fc19186c9052a01fc74784b3208904fe33b81e11ba2085409f8d691d2e1ae418c80bb1a8a21cc7d88d9b1b0e01d433d80bb1a8a0c6409f8d69042a21cc7d88dc09b8b1a8c35c87911ae919de74b8319042a19dc72d8dc38d46411a6e0c02d0115365e1908d969b3700b4523c059011519de74a86771f6221cc10a813f1ad23a5c35c8319017635147c786d71d161a740298e991b36164c7478a47202919de0f08dd1042a04fc6b48e970d720c6405d8d450cee015c33dc05d00be3994747867b1d2616247458e951b7f16f425f88868cf71b3c3e78e948cef085405d8d45027e35a401683190115078610a80bb1a8a04fc6b4802d0632016c33b8e790cf6396c3c18edf027e35a40f08e930f2e3a2c02980bb1a8a3a5c18c821500b619e474c869d10f536f6029887a9ac3013c1cb8d5a90f70e4c13e454d80a640520f0c7810f2a3ce475580bb1a8a016c10a813f1ad20c6474b887b1b0e38b405788791d1e39942a686cf03c20a5243dc7811e72085474b86b90a4a3d9c747467b8176351402d8215027e35a474b83190d4619e233bc677011919e601686b90b633e0c04542158b6208546e845b1827e35a405d8d4509763a4c2598e8f1d2a3a5c3e786cf0a4a39946c3805d062202bc80d8dde842b04fc6b480bb1a8a00b418c805b042a19dc04342158176351425c8e8b1d2a12cc74784bb1d26129c68e87811d5615342d882150b6f146c2a542158a0a163410a84888a9b3a5c05d8d4500fe01e42a645b1817635142598e8f09763a4c2538e97110e14942a6ce651bbe361a2a5c5b70b62185209fc0bb1a8a04fc25d84b309723a4c7478e8b1bb208563588e98827f04fc72d86a31d2e1ae418c854b1f0608522a5cdbd1d1e02ec6a2805b00ba374433d8e64842b371418c80bb0116351209fcdc5063202ec6a2813f1b0e0164045813f1b0e3a5c35c83190f023ec46e0887b10e639bc36b86790a99068605d8d611a8904fe6ed813f02423a4c18c80bb1a8a36ac70b81d5011e06843c2413f8096096c6e28dbd1d1e11b474b86b9063202ec6a28dbf1b0e02cc03c8029027e374402d808b1f6221cc10a8f8f1b863a2a10ac0bb1a8a012c6de8e8f08da096c6df8d8700f202cc014813f1ba2016c6e2831901161e1442081431b7a3a3c68e85250a623a4c10a854b09ce3dca6dfc04b1b8a36fc6f08e6e9b7f02ec6a280591d2e1ae418c830901161e147d887ed10e60d2c7c782c11d1636fc1cb8e989bc302ec6a280591b8a0c640458dc18176351402c804b1d2e1e047558dc11cca377e18886049b8b37146edc3191411376625e80249b8b00ac05d8d450062396c0198e8b005e36ac6e1ce990d6a166c1cb849101be09fa6dec0bb1a8a017c74b86b9063236f40268e8b0d423daa6e0cd1d05db0bb473c4dbd9d2e02ec6a2805f0d72385c7b38dbd1d2602ec6a2805f063220bc3c48dc1011a074c0ea8e791ba236ac74a813f10d63a626e0c0bb1a8a00c40198e5b1d161ad401284c91d2936f605d8d4500be3a5c35c83191b7636f47b3869d0d4200bc4148e8b1d3236ac420859b0a96139c2484dbd8176351474b86b906323d1a6ddc6b91ed536e60288eae804b01340124db7858e0d2a298c52d0a6121d636088749b6b0e4413e4dad8d523cea43cc6c1005a21e26d0c6a91f89367e35f8d9b805a3d1a372c4df0dc9365e093835a9b2b1b041434d938c521d3a6c0c07f206d21e6188808b1eb20a1a18cce9710f20c626b0c1d51c2d21e600780bb1a8a0a9415682ab1cca39e47378e5b00a6013c0258e8b1b5635a425c8d611d1e017c43c8dd107720a4417f83211b0e02bc8104879817635140e888789ac302ec6a282ab1cb60ab47378e79054a399468e86cf206e0b8c1c582790d663a6218cce970176351468e83191ad235846c98e5b054a0ab42598e651cf239bc6c08e8e9b2702ec1558d449ac302ec6a28d61039a00b468e82a5055a0aac7328e791cde) (ReplayFast.packedGroup 6 0x415e32a875ca0a718dc210874ca04b15547924fb58c6e3ed27f8c6b304fd3f5631b8eb68677193c2518540866f0cec1fb83369c6f05cc71b4f1588323fc2399c2d715f61ccc1208ba09d170d0415882d48e670b5c3998ba0945718ac33847338eca3a2c3998a2714551cce7f38ac2836b1ccc0da4e8b8ab628a272fc4470ebd36ae3158eb6976f03747674a278c5240b23fbc4211d351f862108ecf0a163c2a16bc4151b560b5c1ea8b230fc2409405547e185fe36ac5138afb0fc20b5c5da83d50fee176c6bc8b8b05061cec5db819f1b923f5472f4bb5887a404a3fbcafb144e36ac3f08ff514510b5e16b8a2715f636ac3fb8a2896ef0d9478a47f78fc22d045918ac316ee1034132855b1af2392c3398b8b16c2177c2ed842d05060d945da8bb702be067c1bc83a50fe31fec3f842d7944e2bec6d587e10c563a6c74580ab0c563a6c0b8814b1c2e02f419f8b4116462ddc204826506fe1fdc3f182d70e9d4096514835516c11f865a0902520a6104c19f8b2314520d545b082b10c6e3b3c74d80bd029605c45bb840904ca0dfc3f082d0a0a72ee41218ac2a0a31b341495025882a40945dc87631775411e3739016a06b10e41ad42d78dce0b5a817c363080140a63fa837ea03710546bc50198aa619b280bc4150e9d3c6e31584131d3610f43258f1b08b5404e20783d508b5403e03b8290836b06d41e34ffb887a116a7fbc6511e210dfe204826506fd3fc60b882169fdb1abc13d4fbb88723eea7f5c74d1f2b1d3c193c6ab064e1be22dcc68b0b711c660a187190ae90b0e16183789dcb0ee403d8ee49d2b18a474a4dab95f63e546d58a7e9f2b2bec7f58a29082618ac74d874d0ab63e527f5cbb9048e29fa7f4c8070fba0b4a7f3c62b1d293f7632a8f109fab01ec1484f098d5e09e2404c283085a07f41f588090ffe1f9c7844fcb8ee61ff41d24e3b8c4a38ea7e4c55502693f1e35986af0ea13b6606e8ed89f8b0b5c3f0837e9f770d547664fb588421d3a7d7c4dd0a1d3e96210821a8fc31fd43f047df8fbe1fcc7d24fa9829615f27d2c2d507d20df27cec6ab01213e5633886730c8e165c2f54f8b851a3e2a41fc437107d3e4e1ab845c944f289c57d4f8787aa02aa7bcc0ab082239e27b9c55b0ce13dbe314841f0c96110c3a7875d0ebe1bc476840cd81ae03327abc2b706a6043c38584470671033606680289eab1ab480a477d8efa212a7a7cedb07513d363128f9a9e9718ac7374f498c86067c75f4f378c9619ba78dc1ef0cdd3c562168643033e08c41d48e978ffe1ef2560c6c90525289e5148e97174209045138ac3156f10745604a27849209045138ab69da31b140c54b9f8f6e212a560c62b1c652ade5cf8ab704922b02513ca271d9d3a5e2088e9706ae40947684f09874a088c1894ef386ae02aa74cc6af04f93a5e74b8e989da33a5c5dd4e99945610f42088e9908b93b2e21e841108ba39e676786371cf1392620883511c913abe2b585c89d2f3a5c3b18bb89d53036c7674ea185060e9a513cac101b6289a74cc35714513a5e3148a291d2b156c7cb4e938c5239ba1cec6470bb619ba0bcc17907393a3e03b80289d1707bc7374e7985d61d3a737c6490cdd399621b845c9cb719347584b9f848609045cf4e5986ca0a0c40487e70629393e20a8e4a9c9b1c5439445f982ae083a27dc5f909f505fe0bf8e9a9c970d54724c43908b9161e2c386149c7f18ac8274e3b8c8e38ea109c15f042538ee2e9866e9c7301140534e358d6609e2531caa514c608fc56e4e3381b608723d4c7b10f51369670382091b4938c621b83cf1d4138b6769837e9c4f2b8c0618a989c2f18ac3cf4dbd801e0a526d5c23f1585361e315821c9af310dc1e9845a9ad31aa46ba4d45808a09ea68fc059010d346e03a8ea8912b1b0c143467793e610022c8c0771129152635180310f061e047788eab10b609b43028409056203ea09fc0311ea6378a07dc6bd00ba18142a49054817703ec09f8533017515261b2842b062e1f9c40443198d7a068635186d681773a3c0d08e5b027e03ec0f08e650d8619dc05d8d4500620c647a341a181f604fc05d8d45034214cc2598e8e834304fc07d81a10a663a3a0d0c1a10b2236aa0d0c1a1027e03ec0f08e650176351402e83190a9106862c881a11b5516466b08e988a9300bc7ea431981f604fc71681e180ee164207dce311b7a39e407d81ef1d2903ee73c8319017635146c3805901f63a2c019808b0f023aac0f08e650a9241541d086a107b639e418c80bb1a8a361c02c80fb1d1600cc04587831de236f41ba83911af115260f086bd1cc90c9e3488728863304fc05d8d4501f63a2c2568e8f096e0c6207dcdbd03c2399405d8d451b0e016468d8d1f1c4e35a47188e950b2a03ec72d8031061e022c25384bb064e3572187c6a300621af402c87830f023bc4755885b04da21a4302905506ca1024185830f0797201c3ee82d481f707847328dbd00a238c474a86bd0b2a389c6b480bb1a8a361c02c86b51bc20f2c80a84e70a123a3c2538e931af620a44178f470a923e943c4800301f6023c1238e169c630784716ce6501760a946a24e279b7a01447138eaf1d3138ae1ba81ef0309389e0f08e65017635141528d87094e366c3c08f391d2a12fc7134dbd9b7a39e2714c6b500a609ea6decdab03c2399435e80bb1a8a)))) (q (q (q (ReplayFast.packedGroup 6 0xab400282571bc61f1c3e68fb10a6604cc61b8059029a347a6efc6130c0e1454165808307e60ffc17c86ea8c17184c30385150596020c3b683f307fe0be430586eb82722832305c05f09e641ec02982ad1bb600120a6c02b03fe28344ea88ab09e641ec06080510ed60534627400980120ab4004876d0c1611cc6ef460b8c162f7c16583f307fe0be41fc86eb0672184c303851717e613d40878a0c8c170ffc1fc86eb0672043c3b680090c16377e154906c8c170ffc3b680451296181c30980470a2e00241f982f90552302c27a8a0c80130ffc37582ff0eda0fcc17c8009005640ac3058bdf008e0114609894b18161a946ef50339de21faa305c2cb06961fac3058ef1206609ac836d06d00a6011c5f4506d97e60114650502b8c26181c60e8bfd0596011c83f400987fe0fe4375833506720bfc3b6802b0012252c83786a71bbf3ccc3f7cddf0f9500261ff83f90dd60cd419c876d07e60be430982030c0e081477c8517009e08141018ef905fe00ac1008009205641b483882cb06961fac3f7860b1f6240cc0438c49039a07446308cd720e70ee47d05071982612b4840506d81161e143f6834b059641b2815cc1d19ee0b2c8394009840a080c77c800720e2422404787830f0a3b7c3c687ed001230748158cf68013016c02f800906960b2c6098c150d4a1b3c79d8c190f9e41ea844c05b00be08141018ef90402073484480090382422c846c3b919b1422e02d80091e82422a004c6d9180e0024630508b8db2304466b8009859613d4004508980b6017c6818c6b1e823382838c05f000e42048388cf71a0612dc842c5251a1942066098c15096e149460b507185960d2c3f5860b0f1a40cc0648ce50a4a41ea837c02b0c26183430386111296302c655834b0fd61fbc305878d1f6240cc650805118861bb4043800700be03247eb84f30a4a0012376c203040207340e88c9f18b60ee40e046eba0de1bb4375907107e60ffc17c894b162141c61568be88dd70aa484083f307fe0be43b6906f20e21b644a586a704d61f2c3fc86eaa1031bb4837894b18162f7c1539080a00316941d0805b03a24002840c3f307fe0be458846ed87e60ffc17c876d20de41c44a5908118160aa435380470db200ac79987cb0ff21fb4376907b20ea421c6015075840a080483a50818c0e184c3b680470a2e0fcc1ff82f920de41c436c894b040a080484090850d4e09ac3e587f90fda40cc376907b210e41d4618508786120d2a842c04720e63282840c04705522d1465050719296184c3038c1d195641c45fe80470a2e33dc27a82a9161d41c660e861303fe181c1538a9d20e23154028907f8a2e33dc839c4f5161d41c660e8209192541be3038613040a080c77c85170eda01141f983ff05f241b4165906f168b13d45a2506f85962fcc1568b1092b316ec1e3476d87e60ffc17c894d07e60ffc17c876d1296080c10289589297252c8388c1a92970b1c1658ca8928f251c1848305197d251e309860d0c0e184461583071de91db63b683f307fe0be4309820307f2181c1028201199e303c6688c9d12960b3c28a851708d600a412e83351962251c1888c2d0aaa046a3b6c3f307fe0be430982030c0e08143b68ccf181e41bc64e82cf1296145c235802904ba32c414f8928929732741678203040a252c27984f51996331c235802904ba1a1c658848d09962fb414e8928a0df0fcc1ff82f912991db61f983ff05f225341fc83f307fe0be4839876d066641bc30982030c0e081484082cb20fe251c014846b0a2e252c27a9083996a0c146185081981a300c60583050592251a83fd06f05960fcc1ff82f920de24a48398203040a420c165895992b242024a6c203040a25323b6d06f07e60ffc17c90730c26181c29485150eda41fc841c2a3181941fe10182050596252c83d84f31df232e414d80048edb14cc2948203040a41fc165894b20f613cc2358ef9197233f401480050d8601ac343826b091a1f1c253876ca0ff14a4101820520fe302c164894b20f611ac840c955005141fe2948203040a096c77c802920f6267283ecf590115253613d825b0d0a00a24a5c203040a252c4a68028a0f741ec27984ef182541ee60b84f519d541e615482a3193141be1f983ff05f241cc1018205183632f4837802904b632a4163829b125141be1f983ff05f241cc65e8c1b0c26181c235846d0a2e33d468080390d8601ac8378ca9058e1aa414d894d1e6613c43e38d0b1d5640342948c3aa0eb049408d50738406081412e80290d0a41cc60d907504f632a283bc6bb1e8d41d616382a9125541ce303861308d6145c83982c912b141ce342846b20e60b2c4a684f504f63282839c27b1815251e1018205128e250c01450718592302a837c68504f541b660f86b320d63042115c19504553c7e317841b1e3d3886367807f1c4141ae1c98278a0d3030c108459d8d5a1aac2ce46e18dc21852833c25f04ba0cca832c61d0bf1418e76780490fed41861278251137906f60dc81bd0051417e2e685d10ad617ba7f8c3971fe14176235846f0a1d416e39087250d3506fe2208653037e08e2345c68b0cfe1ca20d7c653035e08e282cc6b11b724054071c0e3043d08ce32782330a81238e4ed824313dd2346468824911c51cce2a585388b6716cc30a42d785ae2bec3998ba104922ee23fbc6370fed) (ReplayFast.packedGroup 6 0xedc6668c0f000e1cfc253823b17da12e425d8cc71996141c3c98488847707fc0238043198e311c25584b5199231dc104823b185a28f404c89d2947b07fc1008a0b18be073c506c2231471282e10182010b7a070a39fc0fb141a00ac6668c0f0c2607fc303873f008e01140218009198e32746238ccb0a221e5c27888230ef209b466281f114be055c551473f81f628341db802b199a2fb4505808b0e7e3312506c6a10d46331c0298c9c8e7f1e0c7788cd5141a1cfc51e8cd30e260e4c3944a3d805607fc64e80551c5609b239fc02b00a6327413683750e7e334a506cedf005615dc23f8793198d282e101820100be017402d8cc91962317c2de81cb078233521dbc0070d56334a0a7c05f00ba016c6648cb11e82317a07dcccd040608141db80290d0a08141018ccd076e00a42368cc901f6001c3b68cc7095600245f6805f0d761a846078039029e15dc7e0847e8f170aac6628db51939053e66680fb000e081410183b700521e2c0a78cd2876f001c07d876d198e145c60783ff07e6096c12e82f3193a32c414f8a0b095633243e785230a4a317c6688c2d00ce0eda505c25b193a0974658829f03fe24c449488ed018622942ae8936801308042678008829f1db4663846d199212ac6078729029e133c5f68cc506ea12ac3508039040608041c9886b193a311c155826d0f9a3ec466a808f2012074462f478b8406081434b8f888edb1ab426482cd8a0e123207dcbd7181e001c1ff820303f20fcc102876d0052096c12e86870d2a0bcc64e8cb1006e1a8c35e829f0f16282c36b886f10da21cc7788eab1f623ccc13682cd058a1e4c7aa8f43097e2fb46648d9f1b3603ea505c687094e40543c9c59319a51e2e30986070c151db66658c0f0c2607fc303820108d6331c28884f111f6246c3cb881d108213c425a8c770a9f090c2a7460b8a221be228bc203040a3ffa1dbc6c11cad053e100800985ae31da003c76d0012053c6638053008e32745f682ab07e60ffc17c876d0012333c607814f198e33340298c9d059e0144623804717da00ac13587cb0f9a1e3c7d883b7199613cc25d80c9000e022a1dbcc9d04d61f347d88bed0992145c1db8cc900be12cc04543b78f9e0eda28bcbed0a2e12cc66486cb19a9145e64e82cf16190ede5a28c5e829f00246078ccf0eda1a9427a83b7059e32740228bed0972013c623804517da00ac79d881d10461e3c3c485170112001c0a780c68a2f013c623804517da075463b43b780120fcc1ff82f9076e331466984818d6641aa1dbc6070c2611cc28b8009181e333c27a876d00560fcc1ff82f9193a0edc5f68055198a12041ca8cd2890312040f78ccc890313d41008ae10d4a07fc53381850aee1204411877904d6021414e8b3f19623b9462f81951686175466643b783fe2a9c0218c47029f082463b40098eda0fcc1ff82f90c26181c0048c1b076e145c67a8b3b17f601144a5860b029e026c1378d0b0ed7133c688426f89e228320a7cd01029e30ec1378d0b09e212a459f426f824a12ac505414f9a02011465486a904ae010c6298463005607fc0578065192208244ea80c501321e2c3c98a3d0ed61f340a7826ea0df0804815460b80120fcc1ff82f90eda0edc67a8b3b17f601144a586070c26145c60d906f0a46342c278860aa0df00243b68b3b17f60114654894b076e33d460d8d17055235a46e287cb0fda12d468590870a4a30ea815c2d719212cee004876d076e33d460d802b055a12e4815906f1a0214cc68b86b90b122cea837c4b920db0ab483b502b80121db41db8cf50056306c25c82ad1876366c3c187811f62344476f8eab10e61e5c7d18d0b197a412468b902b0a463d1c680502b8d76347468085bb0986221a1dbc02b00a6011c028894b19522fec62982a7076e34445a28c6910b61f1c755902b011e021c259805d1a0236fc65e502b840608040e68fa10386337c1d085bd077234046ee8cbc968b016c0e880869677149468543b798360a9c3c18ef11bc5053605780c880130fcc1ff82f90eda00240a683b70596184c3038b45167614545fb86eb89e61baa59dc14d07e60ffc17c876d00122d141db82cb0c26181c815847309ea145c1008ae103fe2a9c1f983f917ce090422e8b3aa0570fcc1ff82f90eda00240a68b45076e0b2c0ff8bf300a22f8c5f3820913aa14a40984b45876e0b2c0ff804700862d148368c4918fe08241548a9c968b181c30980470a2e0b2c5a24b0f89563212305c60b01362832305cb3f0daa2c3a1dbc02b17be011c0228c131296302c35282a910b61f34778882110de356460b8523182a12ac35d86d6829b00240a6902b182a1db40158203040a148c60b860b1df2304c83d86a5096e0edc79d460b829a40ac60a808300121db401583f307fe0be40ff894b18161a9c153860b0f961f343f68fb1069e14cc60181331a3e27541258c08a0571db40158dde8c17252c7998c0a829b00243b6802b07e60ffc17c814d0c16377e02f869f055a12cc35d85b08c1700ac29182cb055a182c3c187d30fd60d2c17f8ddf00a231342948c351f46347c65b81d10d923b9c8468c649bbf184c3038517168a3392305c69f0c26080c30686070c22081476f8ef104d63f5c77c8ce509ea12e479d414d8596020c004876d00560fcc1ff82f90c26181c28a860b1bbe13cc83d8cfd00a6)) (q (ReplayFast.packedGroup 6 0x3ec0ff820111be304c60684a911f6302416b809f054623bc485823f11ad23ee361806b040a080408d82ff1ece20bc01382a3050d237e102820304b601140148ef911be335c22f8cf891bf07fc10084f1095222ec47d891b1322027c46f8939047e31361518c7292ff11b409c83f303fe0fe41008c1519ca13c447d891b190a082411f8241189a237c4bf81eb08ad3b9612d8045005139061ff83f9040a080408d8533066924be65c80fb054604e4003820303fe0fe410282011912390412d86af008a00a413e88ef121608fc12088d71d9a24ba720cc17027203ec1ff83f305e600141638e411257080c1028929125600a2720c1ff0086313c6f1c209153936de2498cd29a270a847f24c6b840608143dc8ef9154d319e67b8c3103c232d262ac2d718fd2d3e6db8ca090ef017443b8874967f04c44fd4181840607fc027839103de0602598c4c91ffd2a9e01680331825297e309860d0a8127ae5088a2112c70d0c50749618d7e3d1a4a2cf27019122a675682868f7300c40168c0a8f2b02bc808414d8402335209cc00707fe080c1f982050f2a04e40a685bb1df20bcc52f45bb8a46063c25c84b314cd063e5fa84ab17e5053600381390db61e5425380fb07fe080c1f983fd0c2208144a0846b0d5a3be4179818f17be2fa45fb82c7006e0aa46f184af0f962fd45fc878f0d8e14cc7bf8be1026616ec0a688a909ce1a6c244871f0e39063e1f983ff040a080c3ca89411df20bcc09c84a701f6080415684bb0966342460b8fb3000a33f412b82c71bc614cc7bf87c70f9a04cc61b85bd1f6222ac4f580af00b2319c0c78d1e82731e5410182050f7204e477c8941928212e425d8cea92832fdc25a8bf282731ee43ca80fb040a08044a08bdf17fa2fa416382a91bc61f2c3f6908706962f8417f8139023525061018205055a12e425d84b319d6342460b8fb31a1a001467e846b058e378c3e587cd0fda3ec41a58307197209746df802918ce01445a28c4e8f731e5425380fb000e0ffc1f98aa705e62cfc25c84b30f72306460986ad0a0e12242c98c1e8f732ecc3dc8d1319ee1ab428384890b2634823dcc525055a25143dc8ca7128230e24a2cca1128230c23dcc525055a0fcc1fe86ad0eda141c02884890b260e7c3dc8c43184625061638de30fd740cc84347b987fe0fe42928339005a0ab40ff87eb058e30a4057805906122ab40618b4f1282055c3dc4941818605444b089630ee11fae01682ad0fd61e347788b3b185202bc02c8309018a25044a28b3102a21dc23f5c02d0f061fac5a29087069630946df89469767339467f86ad0a0e12242c98d04967f2a9c3ca84a701f6001c5ef8bfd17d20b1c1548de30f961fb48438be10a4a2fd42558bf917e61ab428384890b262ffa553c79501f60ffc10183f9040a3be45538bfd17e612ac5fa852517c20ce41848b17054635cc5f54aa7840a080c77c80fb055a12e42598ce50a4a33dc1ff83f9067230c41848b168f731e0c043479581f62a9c1568fc1167e2ecc01687950f7241dc72047b98f2a2a9c07d8fc1167e2ecc10282031df2096c2368029009e0ab41ff83f90a4a1ee477287811f623aac3d088731ed6130c6358c3d00b221a465f86cf110e1f3c2d28c5498d741245b083091861315661e8c5518d621a409e81d1197e06941d08ee69ed7344c8248cf09e87016402d8c390f9e3092772c02d011e366c04581cd1872016c5058c249c8300b410282031df20ab41008d0319ca41244398fb1011e022c0e6805d00b632dc715cc65211a07023cacaa701f63f0459f8bb3055a38ac2948523186a02bc02c8d9b0f023aac3ca886901fa32dc17f8e409c572a9c07d8fc1167e38ac5d9c20504063be407d8c1918263b945d98c1c9dcb08141018ef9182600cc35080fb055a1ae48248ee510da305479c8ff2976700cc291906d1829297e3568a5e967f3f0407d8aa7055a001c7b5802d20e23e2459f8f43194d2cfe1f983ff05e607fc2618b3f15862d040618555176541c635d805f1bb6022c6538fb110e61b5c7c7869d194232b4804c4c90a0e3ffe2c984889ed703ec1568c1918161a8c0188ee5182a1aec02f8f6a9dcb03ec1568523183a1ae436b90411dc93f0607d8aa7055a04e45044f9f941631827c4c2ad0c26183430386111fae04fc6e2805d00b2340c65b81e118693d566728ddb19413d0e156813f1b8a0164689853318713b96047808b039a016c5058c069caf410c7c74e2b805a41b26edc05f1bb52cfe26189fe954f2cfc5538bf317f22f7c30986071c562fdc28884f1027228b2715c2010986335616b8be6967f03ec59f83f303fe0fe41008cd317ce117422782d71e7e2bd455e856104862eb2669c6130c1a14da5ebc0af11112d0e0329010967f001c36d8bdf154e2fcc07d83f30c0e03fc5fb852317ea1aec59f8f8f10de3bc459d8be904b63004362893d03152cfe1518beb17de123c6004b3b8552378a553cbdf01f6001c1ff820307e6081477c82f317d20b1c1548dc517fa1b6c5534ae18b763e7a553c6ad08d6080c10286f916822554241802894cf148c6724a5f8a0e024251ec05f092d236e36d8f5a8f2707fc10088cf11a6090446d473f853e327211dc6ad059903ee07d823b0e7e2fb40228c9d053e3314658816119a91cfe1528cc51962123c66a43b787fe0fe43dc423b81f6) (ReplayFast.packedGroup 6 0x2065fc849301e62fb407d83ff07f22fac1998081060a2f7c0ff820102622f9c4eb89ed041208fc5f181e3138904e61638fed17d103ee0038139017e03fc07d483f83fe080444f88a3048222ca18dc03f0d520c6c6b4479591c6287a3c9cc1309563052305ccf1076f12ac67f42cd8d0a1a1c01441e780c6395207fc6ad008e132c16640fb817e04e407d83ff07e60fe407f825b04ba0bcc83c892903ce0b1c1db90750a520cd21dbc25d181a0fe48338c03068f0c1449641e783fe23b412d8c0b018624dc2aa88a481ff02fc09c80fb0c260ffc1f981ff0c1a181c308820101fe011402182f3068e0edc305834f03ce302c6218209151a274c092809b013230a416b82230956316c7eb85619416329a0f3c13901fe0fcc1ff804505e60d1c1db860b008603ec0f382c71809079e1db834707e60ffc09c80ff008a0bcc05f80fb03fe08042b08c130f261e5404e82d70956305460c852503ce300c7978c068f2b02a42678c188f2702fc09c80fb07fe0fe410081250136026460182d70956305460c85231416307419c8c070612073c52d460b83fe080456a8a9d047e296404c89f88ac30b1c6f143b7868e0fcc1ff813901fe011417980bf01f60edc6048c7f058e2cec3e587ed191a133c5868b0f0a4614946499087184d0ede0228c6e868f04e407f8043008a02fc07d82a91816310c1db8c6f07e60ffc09c804505e6080410482d701360d1a1dbd07911be0edc6b9434781f60fcc0ff83f913aa0d1c22e89da81ff04e407d8203040a00a449e82a9054603fc05086851176080445181ff113e1a14120883f116503fe07d8205040600a449e868508da02fc09c800707fe0fcc1fc82010f2a133c3058561013e0bcc13e80ff11f631e422b8793047e092c1268af291f70e446288c8d04123062478cc1319ae31fc104839118911e5615182a90a2e080405388bb05ae237c13e88f1095632d43ca8cd691e332dc3ca8cd891bf0aa447884ab194520fe28b83f307f23b3441f827d1fb241e245dc51718de31cc63c827d0f2b0f447ec4779961e31fa305c6930d0a157437c40ff840607fc1028045120a00a205fc0bf01fe336c2478d0e86373b5479d40ff827202fc12e890b063603fc137c4af096a339207fc31b017e09bc364829505fe182c37d813904ba242c14080ff19ca319c35d813580ca1e5207fc205040602fc12e80ff005209bc0f0860b0c26181c09c890b0a2213c409a88ba81ff03ec05f86130c0e04e412e890b0a22182c1ff83f3008a0bcc07f88fa863703ec05f86130c0e04e412e890b0a2209bc0f0860b07fe080c1f9820508da00a4022804305e6237c47d8797103a208c3c78779167630a4621831b18dd23ee02281ff069e23c448d8b0c91bf12d41a788f11621182e30580be91af00a423685388c1730442478c2084df04e405f825d01f6080c102860b04de305c669846d1ae600a417f8045000a0aa43cdc7ef167509be09c80bf04ba184c101860d040a09bc02288d684df03ec09c80bf0c16184c303825d121614441ff83f307f20bcc46f802b0086334c6b982ff06721e6c47d810f04dd23ee65088f1169e40cc59d479b982612d43cd48f18552328246fc6130406183410288d78052208623685368c170b0446a88210c152356022894c90430974485834f096a0974485834f040608146db882108da00a401580430f3613c453c479b83fe302c60e8c050d520aa435c8fa7209221bc60c8ef1098e09b40af8aa08c17305c1638004869f237c60940bf827203ec1ff83f307f2081410088d705e602fc3cd834f066a334c08d846d20f2080c1028b0b0c1624b4014460b8c2607fc3038201008e02642888ad7153e2c5452d80c3047e30221a7c0bf01f6235c3059079069d222e0ff820111a92086309860d0c0e184460a82c71fad1e6e05f860b07e60ffc46b82f3125e04e407d9079069e20843cd8c99060e32aa3cdc2c70f36222c65a8cbf096a3712445c30719ee12d435e8588904330341838c1c8f37011c495434f8c26183430386110a6630547eb8c85058e2cec3e587ed089e0d3a05fc3f307fe235c179892f027203ec44580bf01fa0b1c59d87cd10421e6c3cb90828f37255448540fd99320c1461440bf81f6222c1fc83ff06660fcc46b82f303fe23ec4a188f1058e02fc64c8c2900c603f43cd87d7193241e47d148fb925e03ec44583f907fe0ccc1f988d705e604e448588fb20f22c2c16384b51941242e101820508d6011c01448fb925e03ec44583f907fe0ccc30583f311ae0bcc09c8613040607fc30382050a2225fc014907912362c4a445c60b11ae24bc09c80fb0406081460a8c0d1806302c236829b11f600a40238c1311160a2a47dc3f907fe0ccc07d8c0d18060c1409a88ac911712d4609460b8c160fcc1ff88d705e624bc09c80fb0c26181c445890b0a2212bc83c81ff040223ec48d82d71afe31fa48dc09b13a6280406189f891f741e4101820511f600a2485d079040608140238029095e23ee47d890b058e24aa485d079118a07fc100809f18de235646a88ed047e242247dc20105ae25241638c6e91173034605829b095e222c18c460b87e60ffc46b82f3000e184c303846b0d0a1a4c30548df858e328246bc1390c26080c306820504b60114014846d0a7224bc10282031df2184c303851104b604e4022802912fe))) (q (q (ReplayFast.packedGroup 6 0xa746678cbd00fe227a2a4c5430c0e184c2878cf504b230ec0cd8ca90182306c1ff83f30c1a15247b882c105ea003c0208bfb096e01641c6829d197a227e722853c871b1aa401f8f531e6509660cd8ca90182306c2a186130c0e08141008259199e047c2a482c1113e01e41c6811b19ea143c17f8325064200fc3548f711a2e32f402086c117f60a7402e88a991523cca44fc0c118360964667811f033632a42a1867900da2fec03b8cbd053a34042a18259199e030460d811f0cf201b45fd84b1033632a40188fe48cf3184c30682050402046c1928536871b030460d804d08d60964667811f033632a41018205040201e408d8029064232f414f893a84b3066c0608c1b0a860ffc10183f3040a0cfc17a82590a9204745fd838d00f219e4014825d197a12ec02e819b19520a9c018891a8cf30e340cd8ca90182306c2a183ff07e60cfc17a8549023a2fec1538c91009a012467a8c53096e07540478fb110e614cc8248d16871b066c0608c1b0a860ffc1f9833f05ea152408e8bfb1922096410182050402340425882d7071a32f412e807700520134269438d8182306c2a183ff03360fcc19f82f5071a152630981ff0c0e081407680e7009a143a1c6c19b1952030460d811d17f600c42588d1284b307fc3038205002e4174077419b8182306c2a18613040607fc303820504b6012c0cd8cbd071a096477c802919ea143c2368f7101de34041728ccf0a9204745fd80331a2515260608c1b040a012c2a186130406096412d8029092f11b47b242598182306c02585490d6a096463486791482333a12cc2590a86184c30685390182306c02581ff040a125c667811f05ca039a24bc06d17f6066c65e838d0542347424b808f03a6324224bc19b197a0964680838d00da2fec15089931a2e1b1436180570f023aac79c9055092e0e842d28eef1a3119e612c8d01071a066c65e807500de30ec5fd82a11e0915260608c1b0096150c30386130a1e3dc412c838d0402152461d811d1922134c16b45498a86227a12cc38d033632f40608c1b0096150c30981ff0c0e0814039807917f630ec12c8cf50a1e03bc1728ccf05420a2a12cc079187601cc5fd838d033632f40608c1b0a860ffc1fc825905ca333c199830505422c4c25f8d10871b25241c68073095e34021c6c0c11836012c12d8203040a3be4014846d19ea12a4680419b8a86184c3068f2d03350966025861303fe181c10280ef122e143a0cdc0c11836012c12d85430c26080c3068205005211b429c80c11836081402585430c26080c12d802908da18340f085368183150c05e892b187625340608955197903061c68bfb050224442a4825b071a2fec4958c3b0a86184c30380bd0a2a080c0ff820501823be467a84f112722a8c014804f125e3242060c02d00ba022c3c08f391d561e0c12c86130c0e02f428a81ff040201e403a8d0118d211943618ddd092e067c0cd8adb151a03043b84549871a2fec016892b17b607e465484bb05561a8c4bf8cbd00ba19e4045813f0a9125fe4958c3b017a150c4aac077000e23fe19080771c8a23fa4a6c38d129312ec5fd438d925630ec2a186130c0e02f428a860d00da0e3400383250642345c65e853708da252467a894319521b0425a829f0b11250e10182051dc924ae4a185430c2624ac5fd860d01e614e42638d109287150c3098607017a14544958bfb0c1a03cc29c894919ea13c4039846d128632f41018205129a00a40228ca909e20a7c25a8b1e929b12d44c7494980e6011c48584c10d0e12324a1c92b17f603cc2a18613017a183403880071ff214f2497c20918a524ae07985430c2602f4306892b125e3cac07d492f925603cc2a186130c1a24bc29e493787720a42497c0f30a86184c3068323116614e2495c9110976016465e8d9b0f061e0476f8f391af6340401685430c26181c05e851519be1e5c67a892b125232a2495c6070c221b4402986b51bc212fc43d827d07221682494c29d0976246e35e82ec92230a9465e438d840a0804036838d000d23fe309860d116614da452c9411cae33aa3cac1ff040222940ff82010f2923ee3b18769144523d62598cc891c703fc03980a903e2182a46fc0fb185a309c22788d9010204c415689fc91b303fc0398c31095630d2468c4b919e1233625a8c30917707fc10088bb11ea233412888fe917722ec46c823f122122ee12588d0916701fc6b948a5914a274412489e2914b093c12089f49147313463b47d1854a0ab465846eb87e60fe41a48a0708ba1da44fe43498c1a181c33841e38c26183429e4139860e1f4443a408181f602045f0807917ea01dc5f586c317be2fb400e82a302720c1c5fe81e317ee12bc2c48c0117e61b141a486db10ba2ffa1a4c1e317ee2fb45ef861307fe0fcc30382f917f6145416586ea83c703ec0408be100ee2fac5f68bdf02720c1c2948bfc82732f845f6807717d60a8c02b807917ea1b0c14387d50fda13ac5fd800f03fe080409c83491146041c4f481e313a5228e0ff820115ae2a7c0f1c24117cd020607d808117ea01f45f28bed00fe2fac18283f901e60ffc19981e289d70b2c1a5418189d62032040c0fb010201ec5f28bf901e62f7c5f681ff040204c45f382231e5e2744154820917d22f8c0c08bee82730b0409c489f81e617b20f1c0f3040204c45f3822313d9) (ReplayFast.packedGroup 6 0xb36007804101f6183430382cd069204bc7c880a8859b003c02080fb0086011c14780a9025e048c30986070a22080416b82cd039e0b540e781ff0402305c1bb8c3685ab0804466822314aa151452842cd989212d4627428f801e010407d80430c26183404d83df05aa131c26781278cf214e2063c0bf001e010c022860d0c0e0b34054828f024e39247c882950ee20f7c0e780c718890b560e78c50851f0b3405f8041008a003c14780a9040a0804724811b05aa13142638d73093a002e2a3800a85ab0804102811b01f602a416a84cf0bd90f7e10081ff13990b5615382010c1a081408d86131ff21502147c0a9017e003c02080fb06be02fc0218045031a0fcc30683f90c0e0ff41ef83dd073e1c9c14783cd1f221cd42f482a6859b02fc007804101f601143068607025e026c0918357059a19c41ef83dd1e3e17bc16a848f054d0b560c683f907fa0f3436785ec859b02fc093c043008a049a153c2d51975049e1f983fd1ec2005400b905b07bd02fe0c686130c0e049c15380bf08aa15e405381a30142197c39f876b0a220b3437c8353040a080c05385170c0e0a5424b80290c1a17b4263866d11761dc62768c6e892f184c24b42cd84060814166476b8c1a181c30884cd121613042e4866d04ba002c45d84ec8e7f184c30683570d663cd426085388d670fcc30386f90d561d3232fc203040a1a4c34a80288af301cc05f8455024e17b22a4c29f095e32da2a3c29f197513b614f8c7289d30a7c65c40bf824e0f2c05f44b780da17b205fc2a7024e028405f811d0722184c101860d040a097446b44ad84ba0e421e5c6130c1a3cc21c8d0790e7e32c2153c1270c26183435780b104f60bc4153433d8c261834153cf3101f5049e07f833d025604bc07d809500e201cc09386af04fa0e441e541278402228c83c82d71962049c25582a687970cf4095812f01f601cc0388095024a03fc1e58c450546311a1e5c3f303fe0fe410088a305ae073c22e879311be0dde1048a0c867b02a405084cf00e232ec16a80b10546333216ac29f194d0a9e14f8ca2824f0a7c65040c7853e310a058c2e71fd9001e00380b11a160ddc16a8d0100be031c67a82a7195200fc00384a70556022c16a8d010d76017c063812719e90b5600380b105aa342a153c0070162342c19e82a7008a2fec0638cf500be1aec1e58127824e1e021e5c007054e01145fd805f009e314c01584a70402022c0448911039a074466f907318d10dde3b58bfa867b340416ac4c31a210a9e66f8d1904b31acc43d41279e72066a063c0070162342c2648d10800f001c83780c7187601e40368126818f41bc00380c718d201bc03e8126818f03cc1538cbd018e33d4003800f0162342c1ff83f307f2080416a8bfb04b204ac0978ccf06660be46488305122e088c4a58ade84b3031c67a80b11a1607fc10082590152306c648822313a2082462981eb19bd0b561538911040232441118adc854f41bc003807f00e2049e68084b317f5031e100902b018e12e45fd40c7800e01cc2558d00800f049c0038cf520de12e45fd8d111fa2337a003c00717f6049c06380a4800f08141018ef9195211ac063802904ba32f414f86bd024e0a9c00380b11a16017416a8c3b0a4a3404259837685ab0814101846b018e00a412e8cbd024e02c468583ff07f203cc45a84b31a02148c68b833d062222b2063c2a7183608141018ef9195200dc0588d0b008e01445fd8c5305560b542738487079634042928c3b015e016464881d50412021c063878f0f090f2e15582a7183600dc12b8127000e07fc23286bb0966017c1bb8c3b015e366c4ee8a250f06054c3b84377840a080408d82ff06423d9c7288cbc85ab344416a86b11a310b560588d0b16623462093c2a7000e306c0588d0b04060814100812f024e2fec6488c3b18d60b5c0578059096612e46808cf51a223be465482ab05aa014462981d50412021c3c1878d018e139c68c83478d622cc216ac46d0406081401486870aaa1232153c0b11a160ffc10183f303fe081410082a7025604b45fd8c9105ae12e467a8ef9009a142448d42a78162342c100825919ea0a9c0208bfb097240aa153c0b11a160a9c68085231a2e1ae4236825919ea1a8410181ff040a039c11380290a4a0b0465e825b187632a40318311007e0a7c45442a784020a9c8154259809a0962153c0b11a1612cc2558bfb19ea010412cc5091ee1066e2568f6682ab164c39440c18256151a058c6130c1a150c12c853902aa030460d80b1009a11ac12c8c3b033632a41ff820307f208141138073197a00a41538ccf06660a6c1a342a78162030460d804d02aa1304102820308d601cc0148687202a145c25281290146175c68841558182306c058804d08d6096461d819b19522f6c0fc8bfb006201640aa82a7044e32f44a48255861e022a0aac25902a9089e101820504ba01fc01440b184b202c40aac60d0c26150c29c40b1833632a467a86a9007e118c2a186070c26143c12c8c3b04ae030460d8bdb03f207fc102854912562fec25b8059054e022c1c687830f0a0b0476f8ef10f8603bc6d6847f04da012427684e90812314c2bc837702b6057c0aa8771016204dc648833f07960b5411387dd04aa197c406492b87fe0fcc0ff8205008204a448dc2f501dd0a9e12c819b1952150c309860d054e)) (q (ReplayFast.packedGroup 6 0xb46068cb71b3e32fa016c01d000e0224153835f154e00b40178c21180a30447f78c1e86bf1af407d80570016022c3c08eab0c0a0d7c1838f4719910d7e00586bd1e8e340a00ec1270a52002c0448377000e1b6c07d801d003e0fcc303835f0d763d1c0168ed118410d7e005808906ee001c36d80fb00ae007400f86130c1a181c3088cc9182a04fc7eb8d070d5e1b141af869a86ef12ec2598cfc86bf341c3898d04869f18341fc875c85ab1a8479d42a78966129c25d84b9176633f20e0c8f51992258466841278016020c0988a08811303ec041800b00f2022409986ea811303ec03f808907f201e41ff833300ae003c00580070a4608ec0938c99196230340e08cb4847712f411d412781f6015c0938cd11956307467b81c1897204fa093c7b91ebe03ec02b81c10fae3ec4045812706222c2c0f184b9069d078e25c8cc683831b0443a8287029f0c446164135997e412465a4127897230c2044c0fb00f2020c0058089024e332c0f184bb0269049e60780fb00f230b403f8cb100ae002c003812710f2148c6684127894e12e466385070da1022607d807900fe020c0058089128e049c09ac0790936148c09989fe824f251c25d8523013b32e41828c3681130fe407d807907fe01fc1998083167d002e003809d00161f4409380bf01f601fc0058127017e03ec3e880770111049e15682ab1939022600586130c1a02242a0400b801602045f680bf05522fa2044c7d10d92049c65282ad024e23d462f8cc9029e0aac35d8c9d1ece1abc05f882f01f6303c3c4800f005a02243c581d1188d049e1568cc4817f012c0e0409d800e02fc35782e7013a41ac04d8d14817f02fc005809b17f102fe04d82ab194d027666e809b8016026c04e812711fe02fa093c2d517dd02fe309809b017e02c4007860d113d02fe04e800b17de0e4404ec09b001604d4309860d013a23fc44f860d0c263cac04ec377017d026e04d855906be0a9c04d812d013a1abc1738127054a31cc63c848f192d049e13c820504063be40ff820105ae021415284b9096632d466b88f119ca40741e88a48813b0a9c04e812686bf0a9c00780b107be08041bb812700fe0b5c259835e87bf156404d435f8556328a153c09b0ab2002c04e8be68137002c04d8be701360a9c35782e718f241ac64a42a78136049e1558c6e81370fcc100809d0986049c153809b001e01dc03d80b1055630a452f8c5b06462b040e9822306be35e44df409b854e026c04e43918556327a153c12706ee0b9c1b08135054d0dde15282ab19310b561528cb2826b0b9c35783f30c0e41ac3a641278016049c5f5829f17de2fa435782e720d62ffa093c09d0016080404d807700f62f845f2822313ed026e26186130c1a026c7228540817f2fac14f8be8813b080436a82d68137081410083210235002e093809d0016184c3068201017e3fe416a82d7054e026c29b820105aa0b5c153809b19b23fe467086b9025e0d7c1b082ff06420bac61781351821026e306860708da131c26282270cda026c3ca42d580e2097448583f907fa0ddc80e82d519ba16f44ac42a787f20fcc22d40bf824e031c00580be824f0a9c04e83f900160fcc22b812704020e4416b80ff00e60dda1c8c0950aae1e521bbccd90956335a153c3cb024d070635782f104f5049e07d80410382080c1028127095a00a2093c0fb013a0fe400583f308ae184c306846d107e0d240958538817f327c14f8cb2813b31e4005c60d0c22080405f81f103ca049c005825d091e242c2e5809d110e182c16b8c96813b09742478203040a027c04e851700523f641e9883f192d0a3e2858f708017049c005846d128602fc0f882a68017049c101820500160d2414780ff1df219e41c8428f824e02fc0f8800b06920a3c1bb82050402046c1ff83f909a214a419a80c7054d0dde10080a505ae011c3054349823a048c07d400b824e02fc0f8800b013a0a9c05881c101f5002e05f828f03ca183430881f10b92049c101820504020b5c30580ff1df2002a093c0bf0402025c038828f024e0b5a147c8a309da031c6374127817e025c03680730126238c2f640bf817e049c147807100de31741518c5e851f049c05f80fb0082145c0e08391194a316c1548c5e83830bc446a4127817e080c10080c7024e316c03781c303820ef41dc81a31932302c14780050ac21694309860d0c0e18447eb85c7095e01ac76e900b19410a3e3068611025e02a426284cf0b8d049e09380bf00e201bc14f8c5c824f0a3c05f86130c1a18441a4837707be0ef41dc84550b8e125c26781270c26183424ec1230a71125e10080a905ae04bc2a484e888ab02fc1a4837707be0ee4505854687bf184c3068611053e31747fc848f0ba2172c6b984c7204e02a4097853c86ef080c30686110402070414f8c5d091e40742e84349840608040e1829f18ba123c63642d59ff2184c3068d73110e0c84262853c851f031c05f82030402315c03781c107721dc2063c045016102fe05f80c70db60b54007804101f618343038349025e02a47c8828e8693003c02080fb0c2618341a4828f0152048c29e42d5817e003c02080fb018e1b6c02382d50c26181c2888c0918fe32241a484f10c1a0fe43af8bc3059b1d8c5e240c7817e031c30980470c0e010400780fb059a0b5428886b285ab04bc05484cf1919) (ReplayFast.packedGroup 6 0x3394044800f0056012402585bb1892328467b852506721a8c618805906122ab4047808710ee1e0c3c08cb51de21e8436788870fb209b43e785a5074205440d28c60811f07340e88f9e811311b4005800703fe0814113828f01de32d409082c105e21af46188ca110be00c402bcead10b500b61ba8326802b0074041800b000e07fc102802d002a015c015803300620a9c09380ef026a0bc43c34057802a00b400e808900ae0bb42368493044e01345338cea80af0074016808908da002c02b8227009a012402581c080af007401680150112015c0058007040608140478ef9026a00146868ccb19721a8c12d408f996a04e402e808f011504d63568dd8811f331c4a3813480af001c15380bd001607e40ff8205001e015c03f807901de053c178823b1942022c5ec8cb5061e30c2044c015005a0074005800703fe0814239808f0112003c02b8079029e142c29180ef05820bc4045838d193a03f409a414f9996053c65c4089811e0054016808905db148c65c805d05da002c2918533029f30dc83e88688113023c3508473002a00b400e800b07fe0fe419a80891962332c6688ccd098614940a78b12811304e44a3808900b2022c09ac7811f623aac439860502690226615808904b701741444139810603cc720808902421ae465c805d1149023e005802d08da089c00e804900961a8404780150106001c0ff81390f063b7c778837704b614cc291800510b60b046e842ed8a46332a12dc3ff07f2096c19c88b284b703cc12d413988da089c024804b0d42023c367808b00b204e4299825ba092022209cc0591e8630da044c6130c1a181c30890851de90056016801d00160bb4044804d0092012c00a81390a660704350808f2092348c67090491a422b847b5408f801e21bc4398edf1de23ec423f808b011e016c0e6825b1882282c628425b84aa1bb20e0c201194231243518cf70d721b5c4398fb1011e2d1466b81cd20e6318209cc04d009611b400580070382328461886a300b2022c7d888730dae1ae467c8cfb027233da0e0c04b0092150c23680830016001c0ff825b1e52139c09b80ed05820c643c18fb11de221cc42d904903810c66045808f00b2308c0ea8c2684b7080441187890116023c02c805b039a309461f83c11f4109560ad826c838332ac6578cad02731b6c38986ab1eb50056044800f05da00b400580150116023c02e805b039a31745058cba802b0074044804b009a0054176802d00163ec443981390382017449441c19f6221cc236800b000e04d436d86c719821aac66187130d3504e66508c990d421af436b408985da00b4236801d0016001c1018205044e04e4273850d04aa0c6404587830f023b7c75580891e52328465a825b10d200a403c81c08633080c102805700ba00a412d8c9884ab00741768139000e1434273802d08da089c005831904aa022a18cc0070a1a139c00587831f623b7c4398f29063232d212ac20303fe0814100805700ba00a465a88ed12123ca440e8c731082153a09cc02d08da089c176801d0016080c0ff820501de0b0409c885b0f9a3ec4045808f00ae01740e68029111631ca09cc007040a07fc07782f1058211b4113800b193a326402e86bd0272022c65587811f623aac43988691f1e0952176c02d003a001c0ff8205005600cc01881270a1a0cb407784bf05e2329a12ac5330381049e05f8ca0805b00740418007040200b4093802b006600c401782ed0a860cbc2868254865f07fc10280ef05e2328462186ad065a12442ca84d685db020c005800703fe081415380ef05e21e1c650876d194d049e176812706be0cba1bbc4e705aa0a9a197c00b000e07fc1028cfd0a160a3c09080ef186a0b0417880591946022c3e4885a85db049c00582ed0f06022c02f805d00b2016c61a8cb718ca42342c842ed8016001c30981ff0c1a181c30882051dbe3bc41bb832f1e52139c07782c105e20bb21bbc5430106002c00381ff040a1ab4286832d092203bc26b859305820bc442d8cac865f150c041820104ab134c62a4127800e1b6c005800f009a012c197812709ce036412a8edf05aa3d52197c04b001e002c309860d0c0e184416080d704aa3bc4176c85b06be3f5a12ac2550f06022a12ac2050402017c02e8059196e30d4197811a824f001c1af8d050d561be2044c4e70a1614346658f29198d00b600e800b04060804016825d011209541af8d030d72049c82488731f62022c047805700b6073471541278016001c101820519ca11ac0268029024e015c176435f801641da153c50b0a1a33aa12ac25d0016001c10182050056000c0198031005e09540938889038201dc014846b1eaa31241788ff119f1049e30981ff0c1a181c30882051fae049c672425583fe081467b8127195507060ff82051862049c6144089803a002c00381ff040a070401582a6805b0074005800703fe081401686bd0112332412a8f47054f00cc0188cc7193a049e28682f101dd022601686bd003a002c0448d03024e09560158f46824f02245ee805d017a002c00381f903fe0814093850b051e03bc09082f1187a32ac0188254824f022468180830016001c0ff82050402376c65582f1192603bc16b850d09a5022635e805d00160c1c1c78874805b00740058007196e376c05f8c98803b002c00380fb0112049c03b801d054e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b60178b44892f107c73c448f881617e223ec2a91b8911ee1558dda88e700dc6d04457828a2c6a22ac06320190f963a1885887bf1d0c38843cb88ce136a18cc40d0631096e324825a878300fc6d643b780d622521d6c4151ff50eae20e8e3282ff18c40bf43918c523cda1c7c07d1b7d0e361518fa2871310ec75d43778d7e0c2436c870086bf07fc407421b8826086a077c6af01dd02561c4809480cf1ac4033422788da089a1a6c4151b250d2603f8886867b1964078818f1d621b1439e432f887606ba18cc62320d10c3e3118ec320d10bb632682a78bbe19ba147c21d20c603aa0b6ce9b043a02cc0b64289891218d482c42859fb61442137c0db1e29096e313901883f33c3c11641e38c86065411641c18cae06960868ea6831f1964224875c82a30cd419c80b31d1d05362a98670827318d410e41358dee3c2a08dc4491c7903f6212845081df012c178827e813b1aac46d4097875a0f941d54095828211f2043c05d0c0901be35782ef04f5019e028847a805718b426e8252802b08fc12389e280131ab48044007802a00245fc802b000e01b41a440078012001c033806f00e60edc003800900ce01bc03986130c1a33c407f853880df129c1538203040a03ec0d2832d00de11b4113802907f20ffc1998ccd187232ec182896480df33fc67884a91a11019e01582a70012002c003861304061834102806701f6069403788d704020b5c63b8c2707f20974833895f060a31ca040c203040a24d4498802880df0a9c30982030c1a081404f88d707f20974833892d111631cc613830518ed019e1ff860d07f218441008073012a01c40378093066617245898ad9010100ae153800b0406081404b802b04ba229c014402b854e08140ff809701f6039c16080071ee2143427382ed0056129c005820100ce3dec720808680cf025c07d82a7000e0bb401584a71ee2143409c820507fe080c1fc833300ce03f445688af0051019e01584a7000e0a9c04b80fb1ee21434102820300ce11b44628028812f00ac004800b0c1a18440398071012e01b403785c907f20ffc199820113f627044f48a05032a020604e8c5e8057002c004802b01f60fe403883ff00da0ccc4fd8073000e02044ff409d98ba0c1461240818c1603fc04e84af19fd019e10281ff01ce0b047b884e7000e0bb4005813900ce096a015c2a700560292033c6a9026900ae1538007034a0f2a004c00b0056002403984c708da0a9c1138205040600a407d8007065a069428b84a50b7a03ec15383ff07f20804052811d0666019c6638c31196a318463f830504462432033c3f907fe0ccc498892d096a0272015c00908da0054005800703fe020407784a7098612fc5fb8bf300ce089c015804b17d22ffc355811b029a21bc8248bfd0db63d6c3898c00829b3b7c7788f29029e139c16080ec8237001c00a800b01de129c00484bf17e61a842368067044e00ac040804917c6012c5f48bff0d5601fc12e8203019a036408d8bfd0d7241247d3886f0aee3bc413683750e521a44359411b801203bc2618fde80cf12fc5f986a117da129c5f586bd05163e3c5f0886d1d5614cc03c8beb0d7a129c5f6820304022ff4144830700ce0a1424c8be50742072a077c14d023600540408007065a2fcc5f6800908da002c0ff82051282142c0908be102a2089c0778beb05820bc47d18be90fa600fc778885a82a300540a68081000e0cb408d894102422f845f38bf30d422fb4004800b07fe07fc1fc800f00560124025852317c62fa45fe833906122ab40c7826d02ae05442278915069a2fac3f486cf110e1e843e785a51f562f920c7c7c71d563e8c4598bea829b046c00a8081000e0cb45f68009001607fc4a0850b051e03b4015804b0582148c2928be910b62ff43f58be0823700540a64009802a001c10081c100120204196818f19a900260e08007054e00240f180fb065a046c13780fb0016001c309860d0a72043c17681f882370804309860d040a14e41a4811a84df09bc67e84ab19d5078e25b8009854e0704005800707fe0fe407f81a501f601c403683330632078c6648cc7095600220f1c06f00e20c3c65b8c15190a319435e81e2863301b410088d905ae309a187c06f00e20c3c3bc8b2118e50c3e35d820105ae12ac3c98cb518c2078e0578223110107060f184cd099e0704153c00f008203ea0e0c2a703820c3a176c1ff040a0bb20e0c095038203ea187c00703fe081419e82ed85e2039a153c33d094e002c309860d03823d140fc425b99ca32d47828c3083f307fc10280e909ce039c160820303f2232401441f9840209742f68f7b010f0bfc0fc86a3026a33940438cb483f3184c30686070c223f5c64c808780d6021a09ac03f026904e664e8cc7007e04e20e0c6130c1a07020f1c0150016001c0ff820101022fd40f184d30d5a013428684910bc2298c5f341e38d76005404084a709922fcc2ac86a1000e142c00581ff051e03b402582c117d21e440a741c1823a14e204ec09d19950696095828e829f00fc3548f328273002c00381ff040a03a407384e705820bc464e86a9026b3cec76a8f32824f093c1248a38811f090c51f40898c1a0fe43af40878d863c0a00ec01d138e05644ec401d82be056c4de40158106002c00383ff03fe0fe400e8015094e0cb40f184b3097612e44a088d1054e) (ReplayFast.packedGroup 6 0x26b4131826904ce0bd417987770dea1bc405e867d04261c3c1ef8bcb0ed615942eb8fbd0d9617221d2c2ff074918e61b18a33034a0d5c1aa83a58c7228145ea8b2b16962dac5cc874106ca275c3fe8ea086c70d8c5c1400b8c0e411c0054363882a0d8c73243798c5e3c5c3a64363a0362f54519835506ae10dc0d28acf160e27d45448b6b169610d411f8157056223541b1841513da362c6378185080218bc80b874d016a1b7c442859b2049075e1b2823f02ae0de41d2829d03ad0de61b2840b047e055c407894906f10e9621a823f03260e92505c19506be078a48ac23f159d069632b843b03490e96485880e86173a8c3fd880704520c2c1d248ff83fe245238ec8ff173119de33b871c922b18dc3dc48ff960e2e0c5bb8bd08ee305142004677922a1dc21b7c02106de19da438cb6b10e22caa1dfc44903fe108476488fe877b0ef41ec4145877e0512503cd5b04fa1abc3a548f582b22dea1b9c2011d9223d20a2c1450e360dca4a5c365085a252a4e0c42f13823dd47504213881618841094a0583f607f454b49ff84ca10247e248218cae20824fec3650c8a10cc0cf8ea11d2e08c24fdc4970ce927e610f8d6105e5264e0ab899293eb2cac1328b4a93e740d422d49ed9c6a3c243a541d7885e19140c981d7045927a61328dd4858b0b141bc430186020e920d5c117035600a24f1c6cb1e7927760ad8ec093b310b421a8b9a93af0ac420487728ceb104c33a49d58fee418c0c349438816250c4aa49d3888619544e387030ec1229622482011d9222943a749cd951226460ab81d8914b1bc4452494d887a264246ac157081607ec4a683790bea23524a6c40b02ae253424749c78caa1a6c2f687070ec127161b2837a92cb1c5c4b24135883e04d24e0c6410ea9264e0ad8ac89287057c4a14991882211724c7c19503b11ce6389873892ff1c4c345873892cb18bc39448d58fea0faa31cc63916aa10bc5b6432991aa1eca05cc3290171257e1b78400878710c41e1495982be0df24aac40b0c42057c1074589885a16224a6c7b30fea0de24a5c19f0c860ea474b822c92931fd43de494780320afa4a1ced306f925060258d5a9273106c45a845a85a7101416945f98e0a17e249ac1bb023524c600c800f01d5039e011801701cd24be3228435045924b620d87270c5e1d42495c041207124a6448844508ba0c94078491b887e245e207887b879e116a2a8c53d10f615442e247eb8932193c3f54915832e064c58049118d221a2439e43358f561ef212ec25f04ba0cd2486c4e304a5242e74b83a49213349c14f8d24817302e44f948ff8c6e07fc7da88a50db603c247ac6331e161bbc45240e38c6a106407148f18ae618521e1cea30fca08a4189818d05020f0a2bcc2810af11cd6357839a86bf23543de40d382fe10640ff86351a9a0d7c06987350ac11f3e32b87ce8b230da42c848ed8f56238e0ec814b0fed237e40d8bd083af1ef43d581d691b310ec80948d7919a2eb246ac7ab03b12166316850e8c7310ac2198b9a862f10c475187e5045e0c5c31c885891a322547ee47938f260b42466c76517a922ee2b381f98c8607e244ac70311291ea63d481dc9153188445448b58fee0e5482948af8bd237da0d5c1ab1fa522b631084071153056410748a7853e37aa0d8c1b11f1522960c780f10cb21b143dc4417882e184c17a860707261d42050c41707020282451c7fb0749227e32a875f0eba1c0c2f648958e0e416a444c4170e4a1bd43a540a185be100203ac23900ea3a9a021c0a11112010c10b488b9bd235b41888df8911301040504887822e08d243dc4dd0a8121e624c85378c9e14da43bc041014521c61418b988d9b1b3403b82948aeb15d430a48698ff61eba0d3c6570472069c753485f80ee01ec6b548598df61d7a420cac120a21d6a411c0711fb11cfe223873e9043063411c47e995821fa2407c6451e3108ce03d82328fd73ba42e447e98fb2403c29d47d1831a08b23e7c3f506d6045c75347c9883604d23e1c64f06911cfe38487050e7d069e0d3811687470e8c2fd822e8f7322dc0c547a19bc237f20f4c1e904711e6624c853a893f06cc24f85cc874707f475187e50746201a3cac1ab0f3105ee03680a4822f045c7c6411584060dac75c4111822a0442071c17b01c51e4e3f187b487d30fa418947918cb23ac23c5c6550ebd1e1e0b5817b00511e1643886d68ee32a140cf8a5487f70fec1f8839a82230444014471d94e62e540ca8aec86db0db438e476b935e26cc34d474386d600a239fc4171d723b241b6869a87470c4c1d182288bdb1cc42f6473582d600a226fc4df09c20afa396c005053e37b2388c36d08011a0e341867f0e791bb623788208c27105c30946eb9d4a114235fc04d09211ace01081c68cf301c4148466d856e105c0038ebd05e5197e05c82be8c270bd4308c3810801181632c84490ec117e6384869a8bdb1cb434d416d8c6205b22ddc7050dc91646220840082ff10640bf4589833e190c11645798df60c522b0c4191d35153e327853c895312a4699454989523ff219ec32f067904fe154813e8a8f1b3c6c0451780ca4082276c4af1b750bde35d82f689d312d42c4428b896a0a2a069c01101a50a263588288850b137414244db88763e4a25ec63b1d7d066e02f819a836b110c0da44b7849a4192115c6430455)) (q (ReplayFast.packedGroup 6 0x5c00f84a710460294346868508da11ac30581c90182077c73082a302c1077e25580c1802e031400f86850d1a11ac236860b03921ddc41184a7014e029413d827d04de39f473184b505461af474688ef018204946b38e0d1b0a08240578da71102077c5484777802e007c2538823014a11b42358a9f1cfa39ac09784b51d19031623687771c8e11ac73e803f002e007c41184a7014e0734052868d096a3a34060812f024a359c7358e0d1b0a0b1c59d80af0f8e1f2c755878f071a031473182091fb20a546d383a105fe077c5278dcc8eef005c00f84a7104602942358777153f2a7c09784ab1cd11dde00b801f1046129c05381cd014a1a34236846b153e030409284ab0eee390c7038d83006e02bc1638b3b0f8e1f2c755878f071a03147308da51fb20a540ef83a105fe293c6e54a9f895e12ac7414a9d93161d9c4dd48718ca21852411c46b08da21c23e2c50b05d603aa376c6490dd91a76236846f0cae1a723c2c7b3108e15f234ec10d0a7113ce32588b689d712ec35080331e763d440d64493848e090c52443b3876a0eca14cc67f0d121be20d6c0590976022a0b0c6bb035a129c2578e83025604bc0928d631cd2381c6c182991cc239cc0b08e88853302bc02288810446372c3e28e72835b124c0d684d109d6124c0d684d11d06011435d8d83150a20b429d876f10e61a746b18f25163e13cc74280c71cd23c14730807105311a7605f8e850d3e0bda275ce07021a0b5a0d6c12f1cd204ac6b181251b062f5c74380af0d7601142ac81ac853333c436481c9052a1a7435782ff1d0a13ac3f68784835b360c70382d70442220473086c900e2208c05381ad0531145e057851694b3193433741798e4e05e218dc4f106351a963528a58952f1b4406f8e28952337341118d84951b1a8c15482f68dab2cac36a8bb888ff00fc23f4a4d8c522932113c053044e388252fc2a50d7a297a402c1f1014d021e1838086898b131409788048a9301942a44a8580ca411253cc6bb1f1d296601c8a5894e7013c6da40a9825e02a2533c82d2089298e35084b91df5297e36b90410541296e08f8f7693c711b44f14a5989ea3cea33dc4b90cf5223e047888f14ab2954122823f15752956579824b152d293620a874c94970b2479947779ace12ac6b1418980e21dda0c1c1832026062210bc413042d242648482ab054a374a17ac42908060d9422882f5102129060ac8329115128fe326843b047128ee0c9835f1e3128e626e8ef692830e4c4a042a180ba0a840454a25945215145164a0d841a2816432866693eb10543a549ef891e3f8c0f149e78aae3c820bcc36907a205e24edc4470eb527363b189e68dcb1bbc37247a58de61c8c3a846cd8d9a1e92495c293052219fc6f2428b85460a2a475c245139908c6216823091a704a449545bb88263e0226dc2bd0b750bb631282ec896f104426d43ff881612da17cc3ff000e1b9c1f982f884bb18a47f5415184ba0542399c64f0e651f7e20487de861f103418748cf919e23ac12688d2919f090c12388ce93a32744525824d151901f62de807c93a3090c1238a3a8293059c0a4463d8c7a18fc31d8b04939b10a40f145c98c9e172219ac609066901f603e84a48d7f143435f49c99a7612ac69e49bf8cfe12924d7c41b0ea11e963d2903d20a10086010801301d526b631b87509293103c7b640158cb6005246acd29054a37a202ac6ad00a9164610085908f0f1e1c74d48a7880e0842438c8711a8212ac6a14871896612e473e41498ae6052200ac015137e09344e84015802a090c4de45c58836416c3a8450f8c66143a06cc0d900510dae3578d4482930dac0a4458f914e375a2c3c58f0b0d049e32a86050892171411c408f824e023c0938a4d049a2a42093c251024d023e123808e89131ab424446bf8d5a1afa402c0730eef0114052474382ee08b2308c38b0c211c761b48d988d971b2c14f82ab1a6d1b2e69882a51c391ace359829f055634e2359cd35054a389234bd06113b609344e4467d832a36c231cc6ad09a50f7e7518f18874f3b243a18400874b0c241828df08273037409c437b82ee08ba1b9c42b1d410d8e1b1824704a227ba1b1c9bf0492272219ac60f0a810c5600c86b2861718c41d542f5886207f418542318c86067c11842b58d2e1a1439442b388920dca134c10d112102d605a8b8284cf10f4133421388160994158842b0506326c72c40b5816a195478887030e0e10f43ae89af04262b3c20988fe842702d47718b6b0caa3c4451981a5160e10c4595843d0df6084c5cc887106ca3a8440087e7033a2d2c133c4111f2506761a0819c842702d47718b6b1466069458384311036084c1e983ac84272f44544823f032a078c19a89cc816b2e0c05a8bd48333414c7ce8fb4816b1d040cc8413146606945838e4b03fa10d45b580b517320d9410980db06ae085c76b83f705e60be40278e9884272cac4fa8b4b08120d041588fe903af1b9c7da40b5882628cc7258b6b03fe10dc22e833f06ae27d45a5840905623ed476786e7016a40bc7f4419983322e0a0cec2b10629066631c8363146606945028bd5159e2cac5838b990e82102c4ec864506ca075c544841508ba392c1fb887116d60e9c1d287fd10061ffc40287b10fe61dcc3df889905660ad43aa86ff061a1c74118864f031a06740cc837b1362) (ReplayFast.packedGroup 6 0x3a21a6c43b0c9a01d451f8389040210541a6881f08b6209406046e5833e10b475942bd857a1b921cbc55502c5026e1cb8b99013623563b48b88872f3f9c50e409b91aa2e6446d88b50156125c49c843920a618dc2098e9b072e385c7da8b1d01363b64094829905261b2a46dc8d51732104c50e8ed91d523fd407d825c91ab414c7da841303fe1fdc7678095143a392c1708401087a233a324c7870eb90536324814c91a3195c0b6cea700ea05b2467c76317392166397872b09e5162e31987a50402195c51c856d09ba14f475a88590eee162c3a8485989ba14f475a877710b1115e24c85c886f70adc1bd835306663b1c22b82f28aa313742a848c98a5203c245bc64b087a1d7244fc6510eb122567718b56911718a43374887848a10a41afc35f0459220620d874c90ef192c314875d0f0e1d7a41fc62b1e6d208e310815f1101205e383870309e50bbe1dc867885970b7c177840081930b2c06440b38166012400b47cf9d4e0fb410e479b80da047480f47958c5219342108e9b1b0e418c75d82390166005a3c3c6c50e9e1b6c0c5447f8e3e027212ac03b1dbe3bc412a847e811b07440464779871a3d6468f47778db61b1c279455f8c4e157c33847438c7e1d0c33347578caa138c381853c8e7f1b2419183b3052504860908f768e1b1cf438e87368ddb013435f84910d621d4200bc0171a351bae00b87868b8b005c2e243a7802e0e9a1bcc01706f106ae00b81aa8d3b005c3ca469b802e271a349c01713a517e600b85f88d1b005c44a40d3802e034a342c017110d069e00b81a68cd7005c3e7460b802e23422f6c017113d045e00b81168223005c08845e5802e1cfa2d1c0170bd905b600b816c82a3005c0a84587802e236a04ec017013906f600b81bc82d3005c0b4455d802e416a066c0170199154e00b8f6e8a6b005c78b4527802e205a0c5c017031513ce00b869a8053005c01444d985d6296a0bdc12502f513560238073098212942e7802b091912a6361806b09520682046c03100b6023224ec071206111c6190893688df275c409446d8d7606820a3c12b10ed050e0a1814707da3a6a106c1590419036615482c70f35033e00b80cf01b111ae00b80d51dc1115e00b86af11b5000e5a180031e8d113e2ac84d881cf235415682a31a4d007e1e88d56802f039c00f89bb0eca005a1d2c847106d005e00b898a86f70adc1a983388663192c3ac40e7802e039a192cf1f0bd10246079809083d307a47c043118cb23c4215ac3cf078903766f98e19062235ba048c3a51115005e04889b3002e3f7406e4177879e0eb2072c40d1151030622b8400813727cc0554091802e182c236846f012219ac46e4091802e1bb43058669066222da040c4410471008e37588ea802f005c01180911366026c32a80811192150c236846b149e10f420a845d132a05dc269409b802e008c04888c91366150c236846f08d618cc2888a4f087a105422e811f0caa3ad2011c09b002e008c31480e507e61d3a011c02301cd026e04d86930d0a1be401180e7002e154c5134023802e03044648325082a1d3415a8415087a0eb472783850662008a192c09b064a1a4c34286330df10c9630380171192030421e8415075a393c4fa8023070a0ad2060c3250182161c198c00b12790c9632a801682ef11b4237849c8137005c04d86550eed03ee82985970fed039e52789b281cb18a4279409b919202444d98905002e19543858967013614a42ac80e504d22832072c0171366187444889250c7e05dc4d989670c7e10c4116818d01ce03941ab8a4e81cf005c060846d08e20fe43ab85870ab9039654889b28137241430e846d08de14e434e80f3124a28341bd4091802e007e513855b1191005e048801708de11b400f85390c92113a00fc01f002e1a34349870d0a6a043c3bb80e681231a34349870d002e007c0728091021e1352048c0e508da11bc235876f0a22037c26a40818a8a267200fc68d0d261c3400f86010c9226cc3498685153a392437c9016803f1a34349870d002e11b4237853906620c9408780fb116e18a44d9881f1539005e34686930e1a0304342846d003e005c23585270bca113c2ab866b0aa622dc1f980fb0e9e026c0488e49107e02022c3c46f08d611c409d85870b4502063bc80808bcb156c4d98a9d0d1a1a4c727870c8abb17442f240e588de11ac31a80e50a21039e237846b01ce18cc28844d588de11ac319813501ce1442060c0c10c16113e4d980dd8ec626ea060c60b1366030452580dd09aa233a06ec8c9089e11bc23588230aba18d406e482391921a4c342882289ab232426a844e94972244227852914952a463b4881f131503060608a91132a150c5254a919c22113c2ac88c8949f1da44c54a4b88da11ac26848658c3a2192011c693004611742008357057d2836492824312090dee31f843106f6199a3d4c8a902b21ea2432c24d0cce21941ff417782ee199a4e4c43113dd208e754882291df1884760488192aa2e7c2bf4085810a077206ec0dd0a21208e37c8fb4835f11240d741df825a077a3c7c9c9096612e473845a38c5e168a287c5550a1d1356236846b013e13523bbc1ff0c6e22da353c24d02b2283207dc01f002e3dc407d460b8ce6155c227c0c1132909be21d8e1e83bf37f42278e6682c318ac33740c58d4e292a060c777018a))) (q (q (ReplayFast.packedGroup 6 0x2ea012ce15000237ec64b823b0176019416082cf1aa60094284812d0cfe122c49885010b1a152c2524065853e364401d828110b61f1c75582870a46016629280dc806f129c0f880a7015201cc70984af1c1d00d602982591c3500ae35e86b91be6386403f8e4480030004001ce151f6e386a000c0031bce00046b78d91192e34bc017802b006a383c01b84a70a9a38542c685850a6100de6978df300ba0ab404587811d56021c09240359a5e00ac6f98d91005e12cc689402b9b2200bc01a80bb0056377c707402b806e386435c803501761a7c15680011ade364402c85250dae384c4398fb1005500de00081e11add00d60008d6f006e0ab46c8802f0006379c64b80351c2612ec4b0811c806b014c3b68e1480570ab401784bb12c212b47078db31e82380a001c0011ade364401d80310d460aa46f980031a5e019405d802b10de3bc459d885b1aa60b0470d8e03009a143435f812108fe384c4b38e18805734bc154802b006a383a015cd2f05520164299802a80cb34bc0188df3055200ec0628ef110de00d4707805903421ae401b4059897614947094035896611b2001c0311be60aa402380031de221bc01a8e0f0d762a340d08e13094e05ea01acc9709821f0c29f8e1a80070aa459d885b018a354c16080bb0a1a3eb2000c0011bce1a8c1548003006a34bc26084cb1c1e384c4a28fbf05ed00d600184a70002379c0188df30552364401d8059148e04fc01a8fb11aa602ec43986bf1c3611fc015cdc31c31000e0008de7006237cc6c8803b00060bfc1848e19005602ec6ce8d2f006b00046f382a91b2200ec06287cd1f6200c46f984ad08f636cc707838f1c2900ae0008de7006237cc6c8803b00060c2470c86c905fe0aa435186ad065a354c05782c70d0e139c6de848c80070aa406c8d53065a02ec06282c90fdd00060798d910d6a000c0008035005e354c69780651be60c141c687d7105a00ac70789451c26132c01240658d6a014c079833f192e01c411380bf0392383c05d86c91c320ddc07f8883094e299a001c6b500a603cc19f8c97000634bc0648071044e072470786c900ca386407f84a7208a2f5c4148d5310fe02fc1bb80ba81ff1b440c48a971f9103260018d2f0d6a03cc6f98305071a1f4c3eb878d105a00ac70789451c26132c07f86d1004a02ec2738d53015e0322015cdf305461ad419f8c9709aa1b1c19b8b1680071ad40298d91192e0ab401581d11c0636cc70a80031be60e343eb8fb1035a0a8470984a709660dec2908e0e80070ee47a0807b05223f6470782ff0d6e12cc001402b855a325c3bc8df3005604767108e0e805700ac25382ad1a3e1e0479c8059208900ae1568d1f0f023ce43bc8df3192e1534368802b1c1e377c4a280bb0a0e384a015c02b069103e607c8e18815b12c47a3406d900a380a01bc1e11c3100c601b8e0f006234bc0568d6f0a663864183806d023a03646a9406d80da38240188d2f006e383c0238986815b00c469780371c1e01b470484c105360c141c680d90faa354c3f6832d06960b2405d406d80da02b4709406d80da35bc01b8e0f024a01b46b780311a5e0a6c36084b50636352c6a941258a663862056c06d1ade00dc2928e0e80db00fc036828b1c2501b60188d2f00da354c0208063006e383c14d85230256386436088750fa63bc4062814f01760b0428580eb015a079a036c0630d5200dc707829b058e35a405787c70d0e3aac278887500ad00c60368e090d5200c425c8a5e80af015c70c406d80ba00dc707829b0d7a01b443a838d1c3203a62998d6e80db00c43e98eab1de2049459d80c5094e354c19680ba80af148c709403780ae1b0c14d84a7096612bc2558d2f1c26382401b80e9008e029459d806d0f8e35bc755845481d3354c02b84a7096612ac6978e091c2a00dc0208509014a03a4498848b0c6210742ca8e9a824b1a8c7e740578d461b0c14d89f0806f1b0c14d812b024a354c6b782c7006e015c22a498780e6130405249678d7212ec4b085b11c1e016c374cf411b65120670d84811c050f0627784b50d421ba46ac83c1007a257e6f38d911ac2386a374c6d9103a1fe4374456d80e201146c445058ada28e227fc42113590dee24690150a0a13fc2c28614838f165435f40138026003c0e34333808a3da2146c43f06a6419c21f82b706660a3420f837b019a080c4af437b883e10fc15b82f91dfa0dea482c42d12cd0836310820c91df057c4774795920a1e52456c24b11590ad621b82b482f3106c0bc4945895e2a123d2c6330f4924ee04d8ab284bb105412e436f84060dba452c41d13f11bae20c86ea8d37110c34d466b883e2292130c2610cd517b622185ec8bc3027c2f0844e857b194478382bd10b1153e26e85550a9d231632888590eb91dae3b18b2e8d33194434ac415087a19263248f108d1f298438582bd0b451a1e01b89451e65097e4e38687130e26dc4e38987082a097c1308401001624ea343c8c50d2a1a3c34386990ed5271e46286950d1e1a1c34c87690ed73a543b549bb9d8a37ca4dbc43d0ec626da4d9c5d913cd26761ca83d8932b159c411498b868611424b3c19f117524f60c685a8926f0d0c18742198c6e0862492c2a31c490536313814c910f190c0ca8886920b07fc2108ec891bb168c78048db8e5e227a19cc3390b0e0cca074c019001e) (ReplayFast.packedGroup 6 0x37ec70180111bcd007e00480bb004e37cc00180011c1201c400f8de7055237ec7018e15098e133c0f88e0f1c26068c6a984730a9220646b78f390642411417780691b65007e00480bb004e37cc038801f1c32325c06380bf0d5e01141b58dfb1aa609f40e4806f05be1b3c7018e0f01420ecc5eb8679065635ba013c2a5053e0a8c6978de7018e37ea00fc01f1bf6009c6f982a5053e34bc0638de6804f007c6fd8c971c0600447fc8de7055634ba00fcc97055a0a8c1548d2f1be6379c701804500de0a5a004c0091bf6006615682a9003100260048df3054a0a7c00cc0271a5d002600180011c1200246f382ab1a5e38547fc84cf1c320f0470940099c06000470486a1192e00247228e191b12012c6a986a509ea20743fc900505821202004c0011c12325c00c800f00ee01fc6b78e0f1c0635dc00f82e505b2354c39f80090d49007e6bb827704f60e0433f86811dda0a4c15f83b280231abc17380b104f20044007838b070240dc7768689057e0ecc1484003800238240018d2f1c36007c76f802d01761a946a98b230556380c4a08de6805f14946b7402d9c3600b46a980390062383c0008e09000634bc019801f1dbe0b547788ecf1586030c5a08a2900821494098402d800634bc017802d1bce00dc701402d8002382435080031a5e00cc00f8edf05aa139c53185771de2053c13682c1005900e60188e0f000238240018d2f0066007c76f82d514c615dc77886a1192e384c2788d591aa602ec0178e151c06386c01b8de704da0dd43a2868b00fa36cc02d85b10d7a1ae46f98e19069214cc2958732806f0e4c0774031800238240018d2f003e3b7c53185770d7600e46fd80311be60a9401b40398d76000470480031a5e007c76f8a630aee0ab401bce151f1e1aec02f886d10e63ce47d88a3d0cf616940e685ea8063380c0018d2f00be00047048033003e3b7c16a86a1006e386401c8e1309da13c46ac8030807300dc70c80011c12000c6978033003e3b7c16a84e714c615dc77880390076354c02082991b2e32946b78ecf1b66145c44982ff03a20a541ac8d910036003c22981828083000470482c105ce379c155814e807704b4175856305320d844988fd9079e097201cc0011c12000c6978033003e3b7c16a84e71de202ec3528d53025a386c4a08de70556053c1608fb501d900de0018d2f00be00047048033003e3b7c16a84e7192e1b240f08e4506460a4c6b78019001e0ebc1da9045105e1e2401b8e13007202ec3528d53025a0b6c0754039992e1b6c4428e1a806f0004704803309e235640d680319aa602ec017c2ab017e379a00fc0031a5e0004704882710fa007c6fd8031054a0aac3698e031be6379c0178c971166151c17f832305c60e2c70c8f090e021b6405d403580ba016c3748df28063007c6fd886f000238240128f8e805f066c707401f90de1e0c0008e09000634bc01982ad2092291c70c8d6f0a6629e470740038002382400f8e0f0d7600bc001886f1f1d000e0008e091c2a000c6f980712062364401786a11c36380c0f8845f14ba09546f3402f803e383c0018df3000238240188de7055237ec70188d31aa638540f8831d015200ba018c0031be601c4022806d1c2900be6b785491c25007e0018df300e200bc6fd8e15003e0aa403680451bcd007e0018df3069238542de901d116600c46f3804503120ccc087828d003e09da018ce15000637cc038802f1bf600c46a9804100d900c60008e0908fa0c6c02b402f800637cc70a802b91660bfc36782fd1ade0d2424e85bd1b2236cc09e80611c06234c6a980af0002382401c8463192e15b46f382571ca5000e00180279bce380c22f8e1a80071af414f800310de00aa001c0271c1e01cc0188dfb0002382414f8edf005e21b475580031c261e5c6a9804102520292001c2810a4614946b78063000500be35e802b80023e3c704402780d600c46fd80011c1200ac709812f208a00fc14f8827105e3bc4013885b076e0b046a3402b8002382414f84a88013166470c40039be6386406e8d94800300040018d2e800300240008de68013002423d8e0e8003000435a8a731c05002600484bf1c2900260008db91c35000670180011bf60024012c6bb0056383a004ce15000237ec6c88c97004a37cc01a8d2f001200bc6f380530d6a35dc7108d8904f6383c03b807b05b212cc6b78db30e7e074407c40099c2a00946f980011bf600d469786a3055600246a980371c8a386402c803b097e13247078e1300be13b202cce15006a34bc25d8e130a120d1c70d403b800237ec0128df31c2a00d469780371c8a386415580091aa60cb405d86d90d46364401d8257126606844378ef110ce09b43878e1b06ea1ac40aa40378556364401d8e1500fe383c0568e1309920ba470d4035808e13340f88f68801300046fd80251be638546c88e1b1f6e34bc0048059011a366c6d98d6f10be11c2004cd91006a12ec3d18e131de2002201ac4a70966383c7a0901d069240046d94025806e01346a980351bce0a7c01280031a5e01746e080598d463e0a01bc0351bce0a7c0018d2f1b2200ec70a8e1b0d62164c80a84bf0992384c0568e0e804b00d46f38e15000237ec0128d2f008e00da012c4a7053e0a0402e84b30976383c7098025009a148c6a980090f8e3aac02c8286801338541358e1b0012)) (q (ReplayFast.packedGroup 6 0x4bc23182271e42177c4738a4d069a3c7c2cb8593124e25c411f81571b1d08ee0a6899e844f156c46542258252009c4d3413b825204bc09f813b134e3c6c2f5883e827718ac737862b1f2e18ac82785950b2e07fc23184650cd239fc28d813a840b19a4315904f03fe3c4c28e813a825304a44d280fb1d2504a64818129029a266a0f0c23f03c5077e09789a8834710dc48b412983f61d04097846908ce188c10281a3044a079c4d0862503be247c0f0864506ae202c11387bb0bbe238411f81291e3238c44ba41df825e07ec311820503ce2684312864d03be19ba113cf9b03c1089609781e712a10816097802d03ce260a0d1c1a30c4607ec0f3812f13423d340f041a38c4607ec3a0812f08d2119c0ef81e71342247c2ef864511c217fc11f81a283cf1d04234846508ce190482641e1825e22fa0efc62303f604bc51f818d03be26842ef834c83bf1d0432080e8837b0d5c71841a1886e21ea097ce95037a078431181fb0356176c2e9802d08c611a423388bd1136077c0ac88a10afa08fc421884b0f6e22a41f181a1025d07860de81ab0bb6174c23184691d2a22e445e889b0c4205642be884b0f6e077c450823f01ca04d445541df8356174c45e81bd0bb6226c0ac8207036a118c2328a3f0b7a16fc0dc8e811eba36a20dec1bd0a86191c5158902837b06f448181b50356174c231846908ce18ac70b904f017a052c7f388bd0393187c27c83a50af906f632381bd0c5607247b988b8839306d476c88c6837b191c47c855f113906263738188836b00b44c441ad88d2119c3108af901c906ae323888a83471edc18c4183817a13e2074c46908ca03a2016c14d005a266a093c8910a66049a019c4dd04a615ac1028203006606cc2518eae806700cc00c84870b3d05a60cf85891e1a16a2016c169005a0e420b4c765137100b63b289b9144e150c0d189030c4605a44d4846308d21194233818312f200b44ab80c309f220cc41d884d0f6e16b42d388a7031a08947e68922830704fc0d189030c4605a44d481ab11ca177c4d281831246090448241ab935210940e6824b032e03ac2f58f1f12dd069e23184651cfd068e0d185df02d223944d48125124611243ca41a38c5605a4273813f0bd636ac463842120a62adc7ca4169918e174c2ed8765089a04fc23189b902d2206c314842120a63a6c10e8289133a077c513416982d2240a0d0c645101905563a983a102a9066e35887488317357c2be416982d223920c4c4f7074a15ea0c1c183112101a60b2806883072324513417b87f20fcc045416d888e022a0b4c9a508c611a431081590f0a22b20aac73b0001053e1b483d1036903a6074884f0b51051e42688430af5050e42788450af904fe2ab8130827b18a433841318c523e5a097c8b1004e232a094c645086a1d040fe846908ce188c40681290f5e0654247896a825711a423285ae825307f423484670bfe1f0411641258c8623ac3de877b022d04864be88b1176e23da08ec4430115045e2348465032a16a2088c7f7029603e207fc40f1ec503e62c085f30b0503be154892481d7123c4348eb281d3119c234880a81bb17cc2f885a681b3059403e40d38cae137431a803f019f07fc0a18614818f10f420a8633018d03367548bb705323ed2064c25f11a1031e12f8648818b097c34a40bf84be1a6205dc25f118902ce12f82bc8163097c34740af84be02ca056c25f0b1502a612f88dc814f097c3bb40a584be205a04ec25f10b1023612f87868117097c43b408784be05b203ec25f08d501ee12f80ce802f097c00b407784be1baa038c25f0b8901be12f837880db097c47f406b84be278a034c25f0355019612f869c80c7097c34d406184be1a4a02fc25f0bf1017612f868c80b7097c069405984be1a1202bc25f034d011612f860a8083097c2f6403f84be045a01ec25f022100ee12f85a28073097c3dc403584be06f2019c25f02d100c612f855c805f097c066402d84be154a015c25f10b900a612f8534804f097c293402584be062a00fc25f09e5006612f8028802319345154009883204e2001cac120a21d62000c0011c12000c25384ab096a12e47078e131a5e385400480111bf600ac26289ba80230064004ce030002382400184b91a5e12d470984ab1c1e148c70c80731c2a129c35081f10152051c6fd8d531c72379c6ba82c70f961fb4843802e8007380c00180010022009c2698e091a5e00cc00480352086000400f8dfb004a38240048f8e804f000c01384c31c29009e0008e09002234bc0048e0f00be125200fc0011c12004469780330012009c43688731e723ec45238d6f003e14a42928e191c1e1ae40cd401f8012004469780011c1200cc01388731f62291c6b7801f1be6000c3508e1309a614cc70c89671c05009e01380bb003e37cc00480011c12412470c86a1192e1b5c35d8e0f0a5614bc70d809d0e8a1c52013ce150012000470490491c32004469780030d421b5c35d8e0f0986384c27784eb01d1007e0008e09002234bc01986a114bd004600180110d76007a008c0270012000c0008e090d421b5c6be886d09ce3ce40088e1309de13a405d8d531c2a131c70789451ade352c7d682f11bcd009e0008e09007a00fc4af401f9c1e131c70a4011804e000a004c0090176004400f8d2e804f133c70a4011804e37cc64b82ad0556) (ReplayFast.packedGroup 6 0x269421e811712de00c4809888913ea23944ab86ad035a069c7dc8cf28253019c4cd84150c661bcc3a7406780ce049a092c62f00521d22090c555200d045e01b8469104504462b8836c80731d7c04483ed0072185436e874e8067175c0194043890a121c052804300b2154430240338c5a00ca074c653006a08f201bc1270ec600da03cc65301d100de0938037120601e44dc8631022d01e63b480371206118c2348467024226344d381010c32249c03c857b03fa18fc42181111019048601b89030c6e045e05f8066822318dc0ff846308ca3b3c3fb8c8f1902321c2ca854b0a0612fc6ae41018ca609bc21d8ecf0fee02bc11c40798c6e02fc03c88e7048e04bc49340798fee052c7678637017e118c197821b124e269c0fe863f007a232c76c80d900a206cc03c8c6281d318dc08682370f9e418c0658034806f00dc4d580e90ed2260a074c90301bb18dc02440c98ae606e40b5903a80cb19440634037806e240a024c655018900de46380371f4a00dc02480dd1d9e1fdc83180cb02ca03a40888101123a0efc0648065134e40fc3b3898082031fdc767814b017a118c23484670afa212441c81170202246208bc7f71d9e032c831806882231fdc0a5802d08c611a423289a3124215f41df8843136a213432085a681d300b408889a30c3e266206ec049006e037407481118c32186c4cb40e9806e012407488331086118c23484671d9e1fdc05e814b0afa265c080c1d709f903a632181fd08d21194233884d101a16a476787f701b2014403cc46308ca01e206ec64303fa00b4231846908ca119c4d189991d9e1fdc028861f01b2052c2be8843109a20342d480799902339c1118079186501265db804881930414080801880af10ec02b407388d211940b44049806e00b4460863b0092019e3b4898880933ed4231821b0fee3b3c3f0814b0a1a0124033803d1349019e640866519d9012663e866519d100f6231846908ce18640c5403791ca00dc0ca803d11d2065c4798441104100f601b8197032a019c01e8769031a244c4b984411ae1010e06e8a38807b06340ca8923087619d411a82390c02413c3cf8049023e19d421d841303fe3ed44fd882506b610040a0803c806f019c31d804308d211942d4884f10aa1eb403980c901d2248c21d85bb0cea0cfc8298fb5077e27ec49c87f71d9e00dc373814b017a07640ed8663022225a43ef894e82231fdc829846301f6166c0da8e43127e256c132897081d3010c03380c908ca11a431d85a9109e20d4074846508d218ec2d488550f5a238a074c2510cc6199423184671d9e060c09040dd8ade00fa064c07311fa03243b488f6819323a43b189070cb202c631780c480e71194234863b0b5221543d687c103fa0494123822d0b1224bc1f380e90c2e186c039890711ee021c47c4073848e24bc0398981134e265c043c655018d01ce123822d086224bc4dc824700e625cc4ae897d08421e940584073a09e052c0ec4067808600b448089a300ce26d40398921024a190c08b8985109e2304318904f02961e7c05e8413087a00b40bf896d0616254c3a7845d0dce0cfc3ef40738cb21124210808680cf00b40bf80671242049405a898480cf00b40bf896d00ce25dc21084410191019e320842f032e04ac1b28f4e808700b40a38901008615dc21080511d9e1afc7854051884218dc376821900a2019c24886ad09fd010e0168147120203742bb85a508c61194088813f026239f46a080730252187c4cc84210272010a094c6410e82118c234812901d2210c2be81cf1c0d04c62d28577026104fe016846308ca33bc6718bf1098e179a088c02d028e240406e81110c3e26640168bb71181044632085770b4a04fc088846308d211940e981d5028616a209fc6410e82118c234812901d2210c09f41b58c821d042318cef1c0e074c07441478ec6037209fc1d10af904ee03989bf0b9d04c601685e8822300b423184651916320c0988c7c81bb03740888902826312fc2f34127805a26c204bc283012d044608889b90c3218ec231846908ca414c7da83bf0d5615ec421884d0b52065c020890e822300b44da83bf12410376016846908ce07f40928643032a045c42788550ef621143e080dd045a0f9c41886190c3e24044c289991db2230206ec02d08c6091c0888900805b049c06e8131036a00b409d89070c56385c82780bd029608ec231846908ce0722093c1df01ba049c321813b027e051c0ca88e6828f06d406e81270276190c09f819f203625ea09fc02d0c42118c2348465028e16a209dc0270369049e49180dd036a049c097c1a51195049e0da8389005a119451f818d0c9a188409f846308d23c4c09385ad109e21142be8529026200b42bb813f08c611943388e0b1cf6189c104848b1ac9037606e81df005a18840fd81e681bb053406e81df0c8204ec47c862b025d04ee06e81df0c8206d4016846308d208940fe813b106620dc4268847044e18ac7d4904e844f06d4234846511d224f451f413b826206d423184670275089606e81df026206d42318467025220cc09dc4f9017a385c48140dd83be06d4016846308ca185c30f814d11f2413c0a580f91086213406e41318a8604c2097c1b5005a118c2348465209e052c2be8843109a169a094c46908ce1d04320880c805b00b44c481290276089401389070c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x199c3a1886303261ec4140870304ed03a631f881b0ca202c413380e91506199c43187b112aa0c6453240e9886218fc3a1886503262dc2072c63f170a2e74066c157147501e6023876300f2069458440798ec6011c091807915a607fc7da9053019a3b3c17080e501fe1ce400040e59f6a414c35586f90dba18dc0ff81b880f3048c2188257082a01e45c28f1f034218fc0748f190f762f3c0728b4c80f310c431f807904ad048e0918ea915a5048e1ab84310c7e095c20a81231e3e38c45ce819305362f3a091c4310c7e095c5c28079891e1ebc751822f045a03cc0c688650a8601e409140e9840e18fc59c827f17261ebc1088ea30a861514117822d01d22e3214dc15906bd0a5e1a089e8852b069457e40e58f620392148c637017d0a2e41c84fa851315643f5428795560c64599428192760c6459b427f956a0c6459c41238a8a2eea08fcae306322a6202ac81b0ca23c4405f8217025210f430384150206042413380b90256047c09183ad07b606b430883a707060152016c5b9005904a60948fdc840b102c10240438402010a07fc43701fd05562d2815484f310bc13c427d800628c209dc4c1027509ee1a8894884f3065c7594275847e2722135c23f13dd01b6210806c808f1da40234225884e10a457340e981e6063403cc21704f101de20d80310e99011e0f480470ea629ec126824700ee0efc57a40778cb6089434b4047808e01e440d8a7b0ca22bd45d28a21171218fc2a28f1903262e843de84990f5607640a58077174e15ac317803d0baa16842e387470e5e023401c407782b201dc55e404780f211243288543031e2e9451085451742043424c82350a7216fc272804701d101e63b4827b04ea01e45ac8a6b15ca186c135881b16a610b409c427b8ed209ec0f442798c9e126413c8ee9011a174213dcba504f601e453d861b103610c43a18193171109ee13a8af4828711e423b814284f315643cc42779112027213ac76904a909c6181880684db0d0c534426b8ec62d7a108c61b0421097e78f8b7484ab07a422481c10369084606186a6835b106c392874a80f31da43b181ad0cb608441268247044a01e403b8af6844b2afc134888e84231d8c0d68a7d04d201dc04741e58ab221e203bcecf01963aa431b81ff1f6a414c35586f909c61c0c486821500ee042419d41ad8d2e06b41b1404f8ec629f2025c27f009e012c10c41b98c9e0894726402d9f0a029a001c1b51c9209640da8651016206d421e8255000625340168a0904be1774809841108b6002c0dc821103ca115a12fc1350cb628942b18c8904221cb2001c6511036000a12ac1b504b210f412a83ac814302841c9874a84ab193c40d82550ebd09663b18a3684af1d8c545421188220b9c16c8211202e1d2c200827504e22592108c2e705b2281c108874a84ab04a444483da84a710443098458847b1d8c5b74129887a04a211dc58f0ed507960f2890884731d3c3a5862f0d1508ce5378a4914ea05a45414227963a05a459342258c5e094a019c64f0065085e24c876e81df03bc717829f1cb908461c3840084131f648078ac105224144119420586ca055c1be4203883e18bc01e874d0de200a40f5c70711b507a63b18bb0808f134402384d683cf194437886f50bca027478341df9f423c720ebc09d113d01c6319807083ab017c05941b9883e180c2b8874d03721d3a0e9c571003d07460e884ab097234b20e8ce05096634aa0e7c20311e1007600e89e11396055c50a41c98bca0542070c6031aa9034606880e0836700fc2b985310b9103860708034828306cc0a041b98dea1ca20c3c6190c362efa016c187005a06a64fb824313c900b6016841d1c921da43b18a230ca2111c72f875d0e0a1c24036414183520062016c187037219940da8e9d083a061c32d821b005a35e431b87f71d9e3f54765874d092e3ed4503816501a21a2c4bf80ab0dce006414981ef03d6127c35982d70ac628045018475028106e64fb8247139d06d63b48a20830f061c08081870ed206b63b183bf1445061e0c38697035e23ea0c3c32f13ca09344e7401b9e4627d2007c01b001e061a0d3c76317a5062e82983271f6906263f0867282df11143ca40698fee05bc0348ece803f1bd4378801e830719dc6d7417f8ed22eaa0b4c3651285051e20582108087196451c856f0a0a112402141438286051a016c16f01c2085a006c02d0019051e0168856828700b43ba41419d221224741413f8e221c3209cc1930e8504c62248201082a0c4419e80b92006063a097ce3f0c5607fc3258f13116e40b441f851d040a1c6430a412b887a207a034c0d100d1049e3dd87bd0ee61ffc18041178c9a10ec20a834d03d2222a039c89f11b600e2033c08d014e171a01bc651006d00f6328856b0c5e1d243a78723006f0fb41f980bb0dc21d7a016c067024e00dc016824300e6248a016c03d00ce00b4039c1a5118d00b64918067087a045c016807302531c0c05d40739352049c31f8073005a01044bc411780ce3f7401ec9b90ec6049a016c6810cfe019c20a806f005a00dc093861d08c611a42338129134a00f40c489f4807b1a0433f8067082a01bc09389a50ec626e401b81fb08c600c4358896f022e057c1268661007a312c1d688e503de33ca016c6810cfe019c20a806f024e199432e803703f600b423187631372) (ReplayFast.packedGroup 6 0xf32031c71f0e46018a0fcc41b0b220c441e7818f0dc61cc401d8031035a1abc1fd419d808a0b3209fc92d0e4e1b7c1cd82cb1dd503062028427131501163b4804504aa01e2022c079040210ec20a80450cea16ec4fd8fb520a61fdc76790630d56296c37c82350dbe10041d88094808b01e4023819d03c2011412689e4808b011c0ce8079018207844f286590162196c2f481e104fa03c40c786c5082a10ec1008a2f0ace208c50c88890bca04fc50480450d9a27d416e82df01dd078625b80c0833b01e40d2825883031d8c5c2408f8ec62b4a03cc079011e03740c0824715e9060603c808f01ba2bd403c808f01ba3ed482986ab0c6e07fc02381810df21b7436d8bab032a19543c58615084615940fc418180f2023c06e8a211d52023a08fc7bd01cb1ffc04b408f80f203940478af5008e186c55e8bab023e3b8c5ae843104ea078c5ba87bb1e3e1ec44228ba7041a159c0ac84f10af9047e0ca863f0c36199c432886116ea3c7c14340e581ca09341238a9881cb011c0f080e50c362a645718b03023e389c0c0840d0f6a1ecc3f188470caa3b8c0588ae715fe159c0ac857d09de3a2c56e40e5808e07840ce81950c7e08ac1398f1f02ee03943dd87b105020c644828b46833b011c0f08acd16920c64061840d0f5e1ed43f287e30caa3b8c7ee80b116d21bec5948bc908620ac40ce83410f520a7416841e183c22c0c32d83ad082a10f454c81810a8627dc32a8ee300920d5c05886070bd22bfc2b3882315d20f3c05087e901de2b720c0ca990c76186c333886510c2218c57487b1108a3c7c0c041e18cb60eb40f08195045609cc78f83cf0bd207146d8422b8caa3b8c0588aad04562b2a139c2990f5e1ecc75187ab03c609cc21881571dc62d4214cc1950c36123c32a8ee301622d445be822b886222ea0f0c26704f9039678c81e30862225203cc07901ca017c09c8047034e18dc31e8a371612413c0ca8e4f02962dbc218835e81cb01e40728047034e3ed482986ab0df21a4414c861b054a199402387370001039603c86370ec60eac51b4079808e18f411581a700f219943b18a3716122ec45698b4d06321ebc75181e108622dbc1aa80e480f3186c15480790cce218c3d88ad306320722154c61b054b048c1238195086a1d0a115c123008e08ac02f80470cca069c3b18a3715a60d5c072c195054a2e7407289051e3e2f3a152ce31170a0ffc146c157065108ae31e81a70246186c12381950cce1d0c4308431086a10b4751822b01e62e7411e828d04b10a8e1418dc685430f646d7429f9db63afa14dc2650506374a14ac91113b5060654c818115fd0a2e32a80b0850f213425e8ba68183196422480751f9a2244100841506220eb405c80c0830307ec2b388a9041a05640c041918322018213fc19100c509de2f48db0830315f41f1818084e7091c4c74253a0c63df43fb42338ed22e9210bc24d13bd08463b48abc83cf1da459e41dd8c5e167401e4107839e2752023c0471dc6041a0e4c7631699041e0838258837318dc7da829900ed041e083804702a33b8c02f41158ed22bd202fc76903d1001e20f844706a60adc08a81b90c0e001c17c86e701ae3a7c3a8815104e61c8402f41b9888e0d4c15b81e71a923a7c06b82730391041e727804681cb091c072402f822a105c37386f5000e19b4388802f020e0ce203cc24d048e2a6a02ac05514a2090c5214055849a091c5494047808e01e402a8003030f0d6c0954055808e069403c804700aa061c05f86370926295a0c3c079008e01541268247017e18dc54c410188560a0c0ce407984ae011c03c810100aa04e612381238ec62c2203cc04700aa095c12689cd049a091c09c405580f22d8c03c8a1100f2011c0918a6d017e18dc40d826700aa061c0d28ae6830f186c31f81870ccd01560918079008e150c2a2805516c1061e43088631d461ec478c828682530c642a28a04824708f403cc04700f2185c05f80790c2e011c20a874f0e9a1aac0c38123000606e4094412380f2061c30b8047082a1d3c3a686ab0c3618740918ac503731be40ff890c830f1d8c0c341298c3618743b18ac68247186c30e8ea9158901e603c8a2d008e048c03c8651103602fc05886370372279418c8211143a28bc4e787b30a8628940b481590f5604a424c81dd143206b4041863884230c6451789cf0f6608440ac88470bee15fa0dcc003141d048e12c8079808e01e409180bf103618dc5c78a81158a10ac0dc8295008d06e631f86510162064c14d8bbc824701e416640e983260d7a03cc04700f202fc31b80e9024604e60d28a98824703a403c80470246150c2a281a500aa2bea091c123034a295a091c139024602fc31b8651016206940948aff15c6047c71381ad04221ed4373828a8273194440d80b1034a2bfc574816915dd03a60238079017e18dc40d843101d204e42a1854500aa2b0a09cca49027224ea074c04700f210c431f881b01d2150c2a281b90246085c11983190f5e3a8c78c805514fd08ce02a8b40842f01545c541b9817e18dc40d86510162099c0dc83190f5e3a8c11780f3042e3c641194217842e2e2a0dccb3501ff2d1c0b48b3681d318fc3288f11087a1d74074812301fe199c43187b1063229a207fc431103603fa091c651087a1d74397872b017e181c1ab8277003e0ae412940ff8c7e)) (q (ReplayFast.packedGroup 6 0x2eb40db819b03222e64595828305620d04544842f0c8a064c04b880110061f9c3df810106263c6437d80f3047e2b3c31b8ecf043a22d4087812d015506de0168bad086e105443d815e8337393c5b54191834a2c1a0bccb4b005a2eb406e8acf081a10f40af8f1f20262f2c54481a5160e08fc5208193032a237c5cc415f805a02d45d6414f89ba143a09dc633072d04c680b874d0dde0e142008825057e09bc18a903e821f14ec24d86d482172db45cd8283165903ae0988890815b09cc3d3406b82be2554769837e80c7146c2e8406186de251c0e1402d805a2332021c1fb084a10141b281571d6603ac3fe87ff0bea1ec43f983eb058a082a016c10b1786043c466810b17862d2c5b582d1005a2e6409b8bb7159e09041588427080a03044088ea305921624079811b17a100b60858bc30c660184583802d00c22c1c1008b6b1696042c5e18633089a0efc32c80ad0f222a24567824b00860302030c8cd16962dac2138061151209140f180c080c32d2c5b582b105a210140858bc30c662edc567824100c6106c0bc83d11796188403087af0fba083c0a5882b0e9e098c0cd406180c6053c5e8864307a20da420d810b17862edc567824108862d2c5b582b105a2109c75180610785018e0858bc316d60b445a58bb7159e0904213840508a2042c5e18b4b16d60b445db8acf1706206c5e886430482110c15884271022204c75183170f6208b40798955031a01ac0314133925a1c9c3d2803b0321018611680f3031a0182016c441021a195c11a84dd0aaa14f40dd81b71d6a01ec0168396815b106c38e86330402137c30a841b021a06fc2aa80ad0a7a3ba418f8f2502760d64099404390261ec445688150f5611040868235031a06ec0db807b008626445bd41d7883602343a78587078902ce26e80b283ab23bc3be829c83371b9c16941118a26145424384e10031010e2aa80431e4902ce0e7864f0aaa153c75a802d0946085a038c0710dde1bcc0ea809d0e420442038c633135e136c03887250e1202ca0b1c6510c6613742aa811b039e042403d8163050a1bbc15e81d68237194431984dd0aaa401c75a81cf0eae128c03d8285014a02742b8834f10e1043e32a810f023501ae1f983ef088618cc26e86550aaa14e43ab88b3079a00ec035819b1f5d018e40987b110221f9475186550aaa401c3ab806316ca0a6415886430fa2195426e84430c660dbc0468063041a0ff41b8857480c718cc046806280771bbc379803a842f01ec0b1407f8e9a1d3c355804080c71e94031827e80c3155432a84dd088618cc8038539011a0dbc1e483c700fe0dc403d8555050a0182090c6f300e1046e38581208217233410b844d09ce03645a58b07080a0efc567862304960c643d8881301822dac085811b031a0a0452082a4842f233411282171706113427380d91732064c5a58405048a3b8c78f8b6b17960304520881511da2b3a112c8cd089a139c06c82450442110c2268655044a01043ae867f0d0201b45674217889a235c22684e701b207341ba826b07b209140fe8c7b1dc6085a167c08d0eb9012e21086371f8e012a135c429089a139c06c82cf0c4609ac46f88cc859f0b3c46642d186862d2a167c2cf1f6a2b3a167c041159e1aac82941e390223a8c0f188de84633d24786823085973aa40c540d997860364163c75311ad085e5b58b4b1706085c5cc42ad833e3d2476d809685531fc437240d981b22eb214ec40b12b105d640d8ba881c309a45794005825a001206cc0d917aa038409bc269160d03867548acf17aa090432a80e117320aa45e881eb055a0b1c5e540e19d522b3c5ea824110360a745e840a78b9a0384053874e825f222402040d9825e2f547718b4b16d60d0c1348b07085203645678241061d036676787f701b204240498359026e156436a416782ce05d400c42c99d460e8a0c5c6371d6e3e940c541dd8bae15ac0ee42c782d22e0c44482bd0eb20b06395809d003e118215ec70300ba029404e8110855b107c01e86f100dd0aae2eb879c8513177414442a9920a252c152cbcb1e3e2e0a14ec41f17aa010433f8681111201bc5c189951795089646b8ee31696089449b8b6a85332f1c4aa8b7e851f28fc147838882ef191c3148176851f3c4c45b85290b7e19ca146ce95151109b61368a7a8117106c045425586ca27f418489c084470a0c04b837304460fa2115c3f105760a3a10ec4190ac205ac03e821c8187030c3c98318842f109c1b2846f018104be0978a8882ef3e5c337851f0b6904be74a89ce803b00746c640ef937a030c4e140c5916e192c78981ff0c5604bc0b0902d0a3a16ca02ac19d008a011c062821700aa078412a40c5808a08cc058c045158a011c022819d02ee031432c818f06221b140588201082a10f432d85e90d06244439e87130e3627d420086f9056e0b74165884101de2c92062c659018a185c05881f917822de424787b3108e27745de4177808a2b140ce8177075a0114023861d051a0714518822b050236c402280470cb60c945bc428d8c3a0f3c5e08afd050e2de20bbc047033a0784022865b158a18745e08afd032a05dc0e2828116f23c7c2f4867d15f905de0238045178206740f08afd158a1874143817716f10a1e0ca8281851a123a139c5f30efd0956128824d157108ae0cb819515d5083622187610af2) (ReplayFast.packedGroup 6 0x1844e885e905462a3a00bc251048e196c1b18017008a2bc2024c0090026012403c8257087a103c78f887b14ae29d44828a8280f3012420781a1002600242d281c5009201e40ca865b1e3e09da03cc1a31e3e169432d85e9038a36c4030c19715dd012602480538ed229ea024c049009f04d4027404980be004c0248009003601e41ac807d0836014c13680550266196c03e805304da01543198443083616942f4807b191a1c743a7803b0dde01843ad407d9e3e16940e2865b0bd236c40ca819f0ed229c203dc5a50cb617a44578db1032a09b203cc0130229014e22183690836169432d88af18ee18bc496871d0dbe197c6b68001011a00ec04883bb027d012620d8009002607fc31b811520a63ed439287210092110c38e82e10dbe0864054839503ad01262d2865b1e3e17a40e280491b61013e02282328093067c04d40318062091c1218a448063294c1268a948013004c00480310092013c273844d00f22a1a027cbb5034d01260048031178218cc02481a680630024009803100fa01ec121809300a6139c02383d5009e023a049c07b0486139c02380531faa273203ec0090062139c02383d5003601f402984e7008e3f541ea840f1af202ac04781c9067e0ac420680c304c6082411d407d9de6000a03dc12300a7139c5da8046806300c4004807b202610f416683d500a501ee516806504b1014e2078052809f05240b88f150196035403e8141012607ca018c0090142004c78f80470aaa1374327840f0cb618cc02790170e9a073c08481030de61bbc390803100f600642508f250a6e120c04685870bde029c15a8fa08143002412c8065008d014e2aa84dd029218cc0278109020601ec00c81670a22026402981f303ee0e641fe85b480eb295c1268a988013006c009817f022a06d43b4843100be3c7c5d3861900122af412180a1008e08cc0f580ad063201d40f340ad8c7e1ebc3d88ea310c608bc116866701e606342a28289174102860b1805e80eb222415e82c1113d01662b4836707c9013e3278633023602ca004cfd50012011a00dcb51009e006c5da823c809f006c536823d01ba021c02a401b8ed22d7200bc009111d004e00b826900b2000c02780130402060422480f1031e1b1402d84110f2225347e68eef028a006a02dc76916e9016602780130ed206040758b74809f004c537804f002e1964009876900aa031c5ba404f877e005e0c08013809e11240e08013009e112480981b48027013c134804f00b2016c0fc8891022611247e68003081e08040098261002e0eb4188805d01420e7a02dc04f00b21124207835b08b90166027876900b20efc3e4805514f5016632c844906ba27ac03a805900b60efc34b80ed00aa353c0778a7680b727ac1ae865b00b61a5c78f88ae80b33f344f5835d0892016434b8df70b7e415a02cc6590892080402380c901c6137431a80590c2a170c0c7404f809e1da446c81e8809f1da412c841b01ae02b40ce804e81af106c100843b096e117422d8257079e067431981308177067412b40b9820a24d2056c2b300bd02960fe8193024e08a418283031f95008e2148022805b080422480f1031e22440168fcc812f0d9421589d70a3100be1b282830b12067c4854023848a008a016c0b90ee1001e01680df000e0694003826911ad001e04b802d083e001c1ab80a5056e09ec21c802e814b025c0568007014a00b478f8ea901b22c1c48a8b0717322cac0c989d90176203c3de80e516d502ee5688bcd0216056452081d907c2228c3d340a584ce00b2003c02d012e029405682b706a602ec00388d68177036c31b88a520a5001e06c81cd111e00b400383dd0219029646b80d9039a02b41ee8179111e043404b8f1f005a222420f80e11bea029470080bb1786040406b812d092237fc2778dfc820338046a8810105f502ee1fb82b90175029606c81cd015a043404b8f1f005a222420f86f1014a0b9c05d8daf07ea077c1cc410d838a060a080c4f50f4102960c6802d015a03640e680a50ced02b604b802d037a02b2070cbad16d60d1459540ad91ae025c097802c8113181c30682cf0111025e05a88d7012e3d5c016409791ae025c0568ba302f203645c38abb0c4603841348a5481c32dcc55d81570816083c3d987f5040902b60568137119902b60bc809701b207341ec802d04420914080810d04062332052c64f0dea027405285ef20be172c25081d2814b193c24c85d10c1e15c405281e4812f0b1c04b8baf16b603845b980d9039a088421881791576223c0ab8a0b02e9025e0c880d9039a00b420f88cd0886195440d807f17062c1c3ae862f0c6e264c04b83bd030a02b20c8c0d9005a107c46688df00fe2e0c443862f0c6e264a086c1cd030a04346c688f5155d04ee2b388511e91036601680df051a036401683571f0e02d206fc0df0dee04ea0bccea9005900361e5800c812b025441e415f8ee61ff41b941118c8209e40cb829e821f10243f982c30ee504360c289931b19040633b81c5054102b62f48da2813f01ec0884097821a08d2041c15703b202b4140402d805a2eb40c881b7173205e45ea802d175a057c04b8b2b1f762dac1418b4b068210cc1ea8f1f17960ab45e882091bd6027c1318e2901061f6c3f287fb0445020e15786d501061774227409f8d96027c36a409782be05e45ea8b4b005a))) (q (q (ReplayFast.packedGroup 6 0x9f403f801a806300140d4402b9dc600140c34029945e05a450e401b800a26545174017800a252c50e4009880603f2002c017005600240028181000a00ac00b801b001229bc01880dd00ca0152004c00906aa00a200dc02b087a00148098415075a04ac06e8e4f1af22ac4009884115d2090c58c802b000a10541ab89ed1c9e006c6bc890903e237bc1418b708063001400b8b80805301ec0044005805600a400280310ed5001600283ad005500a60158415000a0dd46bc80a71f020eb40558e4f08b6233c3b58123011e0cfc1ab823d084607f4121840b13da01140e4400586ea005c00283db00521dac40d8b28805300ac01480318176095c76c8135011e072420583ff02ae099471640298056005c40d80dd03c200c401d802901220ffc0ab81350f6640a40204029802e2a1a002c02b07a600cc19780a7000a2a9456e82430ed600ac05f862f044d0016053802b07a600cc1978e4f082a0dd4002802908ba04ac1fb84230246023c467823d050601240258a0712560264073404b919e0d94205861d0c7e07f411e82f3017a051c3d78ea3045e08246f48c7504e101261ba89ed052e0722014c005014e00ac1e98033065e393c20a8375067e0d5c4f680290246023c0e481fd0816233c216823d008b0d941328c7106ea0ac414d8fe905261b9c11c4029805610541ba835713da114c00280a707a600cc72780bf108218bc014804516ce05a45ab404581fe0a6c0358b9080532ab449d829b15510016053802b07a600cc19780050256048c121808e800b199401583d300660cbc1ba83570052048c0e4824304ca00140474029805610541ba835713da114c19f83d300660cbc7278017052221047fb86fb00522ab412180a080530114121893b155200a414182651935011654c8aef15c607ec10940338056393c20a8375002e069c21e812b01ba09a4420835713da00cc01d824300820114024829b1651012600b8b68808b005c5cb4041802e2d2201dc017159900ce00b8b028057017c3b4802b002e016c0a880088057005c5d5881b00760104022802b022a18fc01980530422033446a4033808a00ec02080171756206c10888d502d200cc5d3402b807618cc1ba80171756063c3978049007a1d2410a802b029d012637986ef013901165db803a8083005c5d58bb7042202c40d7809e8077005c5d5881b0ca2012c0d7803b0596084446a8169174e18bc2b581dd0bae00dc3a6871f00ce01ca01dc1150096090c1658abc805f112c04a4029881201f200bc65b002e00a4727808c80533b8c00bc03b0152023c0178257002e0604014861d047a09d40d28122807700bc00b8029015200ec0548029005e16940f080410c3a01d40228287005200bc2d281e10152010403a899505162a0a022ca57008a2b741ff8157026a1ecc8148ae2807700ec5374041949200ee0438054805f00a480d802f01521694047873b0076004c0918243000100ee01788cf0152023c01d81230486252a01dc1a5005100be014901b005200ec0d2843d202602a4420802f00822b9c5ab894b0035010621e90130092099c020404995d22dc458c819f023e1622020c43d202610544f68041129626541458b9080832b74571829b15dd00be5568ab1154a24ec0178a98807700a421e9013007607ec12181a515ba2b9c574840b082a04ac6bc835710822bbc57189ed08560d9414182b104ca326c0af403b805210f480980a9155a2ac40d28a99082a04ac6bc83571276018455440298ed201240208017015218ec32d8a7b16ea2af45ae80550c3a219413a80ad0a862bd45c4808d040218cc0548abd0cb2063c07880b90e6200ec4ca8749174e00a404b856f0dc102c6446824d04a22af2020c7690cb602340598b8901522af4024863b08861954020875d0cfe1a040618b75132a2e9c092803b0d5a2e942f0807f174202c459e40c387a20da420d81ad0e4a1cd2059c04901662bd42c487bd0ef6067c31d8ebf1296097c5d340498152030c3b3824f049201241348ad2818702a406182431579030e08a80b38cb609a4046402f886200ba058c61d025102b60cb8280815302a476c80dd014e02ea054cbb70096029e5db82ca808b295c0228afc809708cc0228052800b3b3c025800481432b9c0d78b68813f081c121804880ff107c317807e81370d944e04075892601d204bc62d013d024e3208ebe81230734058408d80be235a00bc375002d00261ba8008808b139c0224055839a0152033c0670e9d022610081b2807300e43ac407d85620d040384077881209944e2407186ca2022030c1fd033e10ac1b2863b012e0ea42fe85aa809f0d940ea40499532093c57a401586ea10f41d683d51272005c7278014808f0dd40248047009e3924029404f811a013c023c06106ea012420d80bb008e0da448d844701123f8402981b900a9011e03080bb008e0dd402480710372066414a407180aa3b8c12b406180c20dd4024865b08363c7c785863300fa1bbc03b808d00a6017c0388114811b106c1ba80491c963b8c12c407180e21c242f480a9038a36c40ca8193172d01f633f8681024101ee21c904a80c30dd408c8048802f002400d80130092005c030825680f3067c6e7406180f210f40308243002e24e45244079802e014a030ca57002f04e400b843d049a091c2d2865b0346210478f8939038a) (ReplayFast.packedGroup 6 0x5a480d8a1c800300244e7801b0c4a177c0008f37146d000600489cf000a1d4c005800120361cea005ce3b003500165108013000a28c400489cf000e088400d801513ca3cfc40d802f0051001600d864b0012273c0038221000a279479f8995145e18a41534009839a001c1ba801b00162884122801f001a003c1ec85d300120072006c01f143a064c00383650032002c51082450852100c0e681fd044228c40e288eb0046003462c87bb083e043c507401f800e00640058a21048a10a400f8a0b1461007e0058a210eca206c51b400f8356006a004c421000e002c51082450852100c00d800f145e056c3b28a3702da047401d8a11143a0d7c00483650bf60292007c00b1442004c210800d1462006c0058a21000e05b4829811d007a284438f8a1d0012007c4b1400d80162884003801b11d61ef43ff86e50eca00ac50e400b801a28c400381950016006c0138a37086a073411080191416003c11f8a1d0e7607144f280fb00f100660a581570fee2792007c415003610dc22e833f1412001c0068a31004e28dc21a8629202e1b9c505823f13ca385c24b80bd13fe283a005c01b149a18a480b86ab004e28dc20a8375145e04440ad8a1d086e11743948a0901261c5c005884f08021fcc16e837f141d003600d8a4d0c52405c35581cd000e0dd4323800d047e04f471d89e5042a1ca4345810704a601b42b88062801b006c3238629202e07340038375001a279471f8e1702c2071c09e90631c761764083800f1452028c28d81d0801b001c00d804902ae102c00d8647149a18a480b86ab082a0dd42bb895514820854394868b0f66063401285710f56172c2ec8a09010a28a2003c01b002e001c51b8645086a003400c8a21006228745268727006628bc4f28905146200844e7815901d100ce00d800d0062287400c8a21002e18a40038a37086a191475b8e3f139e052c0744031803228840d180168033001c009c765146d003600b8221003600342268245008d003600d8a21149a2884009801b001a191c0038a37086a191400b87550df618a480b888b027a176c4e7823f13ca07fc70b88b520c61f8405587c509b213942db85408027006c0068647002e225c44c88450f5638ec0d18a2f143a004c4f2823f0032273a009c01b0c8e005c3158eb71c7e05844e7814b0bb2064c07c8a290972076a006c007146e28c421a8645002e08840d18a1d20461cec3938a2f0026024c427877b10a6211444c80590eaa00344e781c5047e279445a8dc8801b159c00b81a3143a001c51b86450e8207f400d88c31b56404c4f284390c422844760813b0af603d407b86ff0dfa05740a981430019001e00b8221003601140198039000e288445b81a30061001e00d844d000d00ce00d80170066273c5da8a21085236ac4f280450c52106c0b6874f0e4e1c8408e8a2f143a241451885db003e283c4f5830f0081007e0f5801e8067005c00d81cd0066279431580c50832288401d808b02da3ed408e83f51422287401b87bd1d461eac40881d90182052c507821f05e20f741cc403b8036064c08e8a1c806700ec019819310362872019c03b003600cc0138a208067006c01980499c7628ba01dc045002e28c401d8a1d120a1c9c517403b8076005a022c01b008a005a003c007008f3cfc6d589ce808b18a4440404184b628b201dc01b0886022a01cc01b007228840628bb513ca273c11f828f13ed00e600d844d000e273c6d581af1e7d001e00d824b048a27944fb84191b0e001c44880af1f9900de2c48a31085a006c6d589cf032608a4079862b0c96414c0f5805d00721d642e083348067092c2038a408013064c122800905ea20442fd83de80631c4c7e1402f8ad618a4323817b007a077430a86dd006e027403783310d8e0aaa00bc0171d2a2862016c201022e28fc0bb8388803b061400e40078c561582001c0031d2a001a010c6470033176c4454015803600463158005073a28c2002cfd5003600140088413087238fc22d81ef1e95004600d862b0b4a005400881730bbe05f471b82ed0ce619bc304859f1f321424358804d1262008424681cb099607d2008c5a5002a004439d801b000a04643fb8ecf1f6a1afc1eb8e75000239dc2f181ed05ae12e469f4015800a006c21f862b03fe10847d287f720c6414c7da81650d561ca41b88efd056e0aec11580190312388c0d840119dc60016002802d1b56053400a4005800a00b46d5801114261d9450d4005805a36ac002402d80223f540018a16802f000c5c14011805a005c01787e1002100be00b8069031500b60018017077e28d40168765143d00b68318056802f005c00d87650fee10846c3844d06ea07fc01690531f6a0014017402d884200ae08e8a368037000c51940178036053400b401b9442005c1ba8014802f28840018375016900563fb816520c6414c31b821b1cde21ac7bc825c800b3e948298fb50d5618dc0ff864b144e1a2c10a872900da1c5428e83308007005c00d8005000600545da8046802728bc1188a1c8007001420780031252004a002c003000a2862001c0030037001412c40038006005e00281b480070dd4002843d002e08040c780f10d8a3f344488145082a0eb4095802d080220940018eff13e9005e01580171d9600c200bc02b1d9600144fb801b0056001400b827c8037001401589e5000a)) (q (ReplayFast.packedGroup 4 0x27dc2d281170011001600089f700360efc4f284490116005c00385a5022e28840028a2f132a013c125800a800f006c00089f7000e00b45104007800227dc518801b0c521934100844d000e273c00689e502de418c767800f006a034405b89eb06ba16d430a85c31cd9003e00d8629146200044fb81bf000e273c00689e50fee3b3c831844d000a193411b80d31366022401f805114521e6c067816b0a5a0f643c7400d880e0014517800113ee092c5208765031a3f3451b4007803618a42ed80068017287472d89ce80131d945104005800a006c3148007800229644fb4005803600044fb864d0bbe174c4e78a31000e00140c6819701022872003c01b000227dc2e981171442177c4e7824b01f62792002c01b0bbe273c00089f70ba6045c5108a31000a2874220879513ca1d9451b808b002e020c2f88280800b006c2e98a31000227dc00289e5077e055451b40058036177c4e7800113ee174c08b8a210c521d9451b866b1e3e283c02180168003006c00489cf001600345188009139e0014003901b143a00045078a09055201da000c0050036009c51b87410012273c80d8a1d001a28c4003840b000239245048a1113fa0954038830d0135003600d80090042273a000c009139e006c000800b80222792000c0050012273c0038001145e) (ReplayFast.packedGroup 0 0x3000e001451b801b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29574 : (runProg 6 (evenMask 217) (s29574,get4 s29574 0) p29574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h56 h60 h64 h80 h84 h103 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4790 u8 8) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6022 u59 59),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),(R (R Z7439 u28 28) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z936,(R (R Z5025 u56 56) u120 120),Z936,Z936⟩,⟨Z1737,(R Z6311 u80 80),Z1737,Z1737⟩,⟨(R u113 Z2507 113),(R Z7739 u59 59),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z328,Z4171,Z328,Z328⟩,⟨Z1149,Z5298,Z1149,Z1149⟩,⟨Z1954,Z6582,Z1954,Z1954⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z506,Z4527,Z506,Z506⟩,⟨Z1335,(R (R Z5639 u56 56) u120 120),Z1335,Z1335⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7093 u59 59),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,(R (R (R Z4855 u8 8) u56 56) u120 120),Z724,Z724⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6094 u59 59),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2336 45),Z7492,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3983 u8 8),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z995,(R Z5078 u84 84),Z995,Z995⟩,⟨(R u103 Z1808 103),Z6362,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u52 (R u49 Z2525 49) 52)⟩,⟨⟨Z383,Z4235,Z383,Z383⟩,⟨Z1180,(R Z5376 u84 84),Z1180,Z1180⟩,⟨(R u103 Z2008 103),(R Z6690 u58 58),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u126 Z2979 126)⟩,⟨⟨Z533,Z4651,Z533,Z533⟩,⟨Z1360,(R (R Z5713 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2185,Z7210,Z2185,Z2185⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z780,Z4911,Z780,Z780⟩,⟨(R u93 Z1591 93),Z6170,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z7523,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z256,(R Z4031 u8 8),Z256,Z256⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨Z1848,(R Z6438 u58 58),Z1848,Z1848⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z440 65),Z4313,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1202,(R (R Z5469 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u103 Z2029 103),(R Z6841 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z559,(R (R Z4735 u8 8) u84 84),Z559,Z559⟩,⟨Z1406,(R (R Z5803 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2229,(R Z7313 u44 44),Z2229,Z2229⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4946 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6254,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u64 Z2445 64),(R Z7590 u44 44),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z290,Z4099,Z290,Z290⟩,⟨Z1131,Z5213,Z1131,Z1131⟩,⟨(R u109 Z1906 109),(R Z6518 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z480,Z4385,Z480,Z480⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5547 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2074,(R Z6956 u58 58),Z2074,Z2074⟩,(R Z3263 u125 125)⟩,⟨⟨Z594,(R Z4761 u8 8),Z594,Z594⟩,⟨(R u29 Z1469 29),Z5958,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2283,(R Z7406 u80 80),Z2283,Z2283⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z682,(R (R (R (R Z4795 u8 8) u56 56) u84 84) u120 120),Z682,Z682⟩,⟨(R u29 Z1505 29),(R Z6042 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R (R Z7451 u59 59) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3841,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z960,(R (R Z5047 u56 56) u120 120),Z960,Z960⟩,⟨Z1759,(R Z6318 u80 80),Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R (R Z7752 u44 44) u59 59),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4190 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1158,(R (R Z5309 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1963,(R Z6602 u44 44),Z1963,Z1963⟩,Z2831⟩,⟨⟨Z510,(R (R Z4539 u56 56) u120 120),Z510,Z510⟩,⟨Z1343,(R (R Z5659 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2166,Z7174,Z2166,Z2166⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z745,(R (R (R Z4864 u8 8) u56 56) u120 120),Z745,Z745⟩,⟨(R u29 Z1556 29),Z6114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7501 u28 28),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3990 u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u52 Z1002 52),(R (R Z5098 u56 56) u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1819,Z6382,Z1819,Z1819⟩,(R u49 Z2532 49)⟩,⟨⟨Z391,(R Z4254 u84 84),Z391,Z391⟩,⟨Z1190,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1190,Z1190⟩,⟨(R u103 Z2013 103),(R Z6781 u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2996 u124 124)⟩,⟨⟨Z542,(R (R Z4679 u56 56) u120 120),Z542,Z542⟩,⟨(R (R Z1383 u28 28) u59 59),Z5738,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R Z2211 u44 44),(R Z7263 u59 59),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z787,(R (R Z4917 u56 56) u120 120),Z787,Z787⟩,⟨(R u93 Z1595 93),Z6194,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7534,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4036 u8 8) u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1108,Z5173,Z1108,Z1108⟩,⟨Z1855,Z6458,Z1855,Z1855⟩,(R u113 Z2614 113)⟩,⟨⟨Z455,Z4330,Z455,Z455⟩,⟨(R Z1222 u8 8),(R (R Z5495 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6903,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z563,(R Z4740 u8 8),Z563,Z563⟩,⟨Z1410,(R (R Z5839 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2237,(R (R Z7351 u28 28) u59 59),Z2237,Z2237⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z898,(R (R Z4962 u56 56) u120 120),Z898,Z898⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6274,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,(R Z7645 u44 44),Z2466,Z2466⟩⟩,⟨⟨Z295,Z4123,Z295,Z295⟩,⟨Z1135,(R (R Z5243 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1925,Z6537,Z1925,Z1925⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z489,Z4443,Z489,Z489⟩,⟨(R u93 Z1281 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2089 45),(R Z7029 u59 59),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z601,(R (R Z4768 u8 8) u84 84),Z601,Z601⟩,⟨(R u29 Z1477 29),Z5974,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u124 124),(R Z7411 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z695,(R (R (R Z4822 u8 8) u56 56) u120 120),Z695,Z695⟩,⟨(R u93 Z1528 93),(R Z6058 u28 28),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),(R (R Z7461 u44 44) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3868,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z983 u84 84),Z5062,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1763,(R Z6330 u80 80),Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R Z7798 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z4210,Z340,Z340⟩,⟨Z1167,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1167,Z1167⟩,⟨Z1972,(R Z6634 u44 44),Z1972,Z1972⟩,(R (R Z2916 u58 58) u59 59)⟩,⟨⟨Z516,Z4556,Z516,Z516⟩,⟨Z1347,(R (R Z5689 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2175,(R (R Z7200 u59 59) u80 80),Z2175,Z2175⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z750,(R (R (R Z4890 u8 8) u56 56) u120 120),Z750,Z750⟩,⟨(R u29 Z1567 29),Z6130,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),(R Z7509 u58 58),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4007 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6402,Z1825,Z1825⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z400 u80 80),(R Z4274 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1194,Z5418,Z1194,Z1194⟩,⟨(R u103 Z2021 103),(R Z6795 u28 28),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3043⟩,⟨⟨Z546,(R (R Z4695 u56 56) u120 120),Z546,Z546⟩,⟨Z1389,(R (R Z5749 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2217,(R (R Z7300 u44 44) u80 80),Z2217,Z2217⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z796,Z4928,Z796,Z796⟩,⟨(R Z1627 u28 28),(R Z6206 u44 44),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u109 Z2420 109),Z7541,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z4054,Z281,Z281⟩,⟨Z1116,Z5186,Z1116,Z1116⟩,⟨(R Z1865 u116 116),Z6478,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u60 (R u52 Z2636 52) 60)⟩,⟨⟨Z465,Z4347,Z465,Z465⟩,⟨Z1229,(R (R Z5517 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u103 Z2057 103),(R (R Z6935 u28 28) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z567,(R Z4751 u8 8),Z567,Z567⟩,⟨Z1442,(R (R Z5853 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2241,(R Z7390 u59 59),Z2241,Z2241⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4991,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6295 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7688 u28 28),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z299,Z4134,Z299,Z299⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z1937,(R Z6542 u44 44),Z1937,Z1937⟩,(R u126 Z2769 126)⟩,⟨⟨Z497,Z4467,Z497,Z497⟩,⟨(R u93 Z1293 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z7082,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3320⟩,⟨⟨Z611,(R Z4774 u8 8),Z611,Z611⟩,⟨(R u93 Z1486 93),Z5989,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z7419 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),(R (R (R Z4834 u8 8) u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z6074 u44 44),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R (R Z7484 u59 59) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z988,(R (R Z5069 u56 56) u120 120),Z988,Z988⟩,⟨(R u103 Z1796 103),Z6350,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),(R (R Z7846 u58 58) u59 59),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4219,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1175,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1175,Z1175⟩,⟨Z1976,(R Z6678 u58 58),Z1976,Z1976⟩,(R u113 Z2933 113)⟩,⟨⟨Z524,Z4603,Z524,Z524⟩,⟨Z1354,(R (R Z5698 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2179,Z7205,Z2179,Z2179⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z4904,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6142 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R (R Z7515 u28 28) u44 44),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),(R Z4015 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z5139,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u52 Z1834 52),Z6418,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u52 (R u49 Z2576 49) 52)⟩,⟨⟨(R Z405 u80 80),(R Z4280 u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1198,Z5453,Z1198,Z1198⟩,⟨(R u103 Z2025 103),(R Z6811 u44 44),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3047 u124 124)⟩,⟨⟨Z551,(R (R Z4719 u56 56) u120 120),Z551,Z551⟩,⟨Z1394,(R (R Z5779 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2222,(R Z7309 u28 28),Z2222,Z2222⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4937 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u128 128),(R Z6235 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2424 109),(R (R Z7550 u44 44) u59 59),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z286,Z4078,Z286,Z286⟩,⟨Z1122,(R Z5198 u84 84),Z1122,Z1122⟩,⟨(R Z1870 u116 116),(R Z6498 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u49 Z2682 49)⟩,⟨⟨Z472,(R (R Z4356 u56 56) u120 120),Z472,Z472⟩,⟨(R (R Z1249 u84 84) u120 120),Z5533,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2063 103),Z6949,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4755 u8 8),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1462 u124 124),Z5915,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2273,(R Z7401 u80 80),Z2273,Z2273⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z931 u84 84),Z5007,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1730,(R (R Z6306 u28 28) u80 80),Z1730,Z1730⟩,⟨(R u49 Z2491 49),(R (R Z7725 u28 28) u59 59),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4155,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1145,Z5271,Z1145,Z1145⟩,⟨Z1946,(R Z6558 u58 58),Z1946,Z1946⟩,(R Z2783 u120 120)⟩,⟨⟨Z501,(R (R Z4499 u56 56) u120 120),Z501,Z501⟩,⟨(R Z1328 u28 28),(R (R Z5621 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2145,Z7086,Z2145,Z2145⟩,Z3328⟩,⟨⟨Z618,(R (R Z4784 u8 8) u84 84),Z618,Z618⟩,⟨(R u93 Z1491 93),(R Z6002 u44 44),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),(R Z7430 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4792 u8 8) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z6030,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z7442 u28 28) u59 59) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z941,(R (R Z5038 u56 56) u120 120),Z941,Z941⟩,⟨Z1751,(R Z6313 u80 80),Z1751,Z1751⟩,⟨(R u113 Z2508 113),(R Z7741 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4175 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1151,(R (R Z5299 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1957,Z6586,Z1957,Z1957⟩,(R u103 Z2827 103)⟩,⟨⟨Z507,Z4531,Z507,Z507⟩,⟨Z1336,(R (R Z5643 u56 56) u120 120),Z1336,Z1336⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z7130 u44 44),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z729,(R Z4858 u8 8),Z729,Z729⟩,⟨Z1553,Z6102,Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z7493,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z189,(R Z3984 u8 8),Z189,Z189⟩,⟨(R u52 Z996 52),(R Z5079 u84 84),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u103 Z1809 103),Z6366,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u52 (R u49 Z2526 49) 52)⟩,⟨⟨Z385,(R (R Z4239 u56 56) u120 120),Z385,Z385⟩,⟨Z1181,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1181,Z1181⟩,⟨(R u103 Z2009 103),(R Z6694 u59 59),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u126 Z2989 126)⟩,⟨⟨Z534,Z4655,Z534,Z534⟩,⟨Z1374,Z5720,Z1374,Z1374⟩,⟨Z2187,(R (R Z7241 u28 28) u44 44),Z2187,Z2187⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z781,Z4912,Z781,Z781⟩,⟨(R u93 Z1592 93),Z6178,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),(R Z7524 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z267,(R (R (R Z4033 u8 8) u56 56) u120 120),Z267,Z267⟩,⟨Z1096,(R (R Z5153 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1849,(R Z6442 u59 59),Z1849,Z1849⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,Z5475,Z1203,Z1203⟩,⟨Z2030,(R Z6849 u44 44),Z2030,Z2030⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z560,(R Z4736 u8 8),Z560,Z560⟩,⟨Z1407,(R (R Z5807 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2231,Z7315,Z2231,Z2231⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,(R (R (R Z4948 u56 56) u84 84) u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6255,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2451 64),(R Z7598 u44 44),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,⟨Z1132,(R (R Z5218 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6533,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z483,Z4387,Z483,Z483⟩,⟨Z1254,(R (R Z5555 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2082 u120 120),(R Z6994 u44 44),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z595,(R Z4763 u8 8),Z595,Z595⟩,⟨(R u29 Z1472 29),Z5962,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2286,(R Z7407 u80 80),Z2286,Z2286⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z692,(R Z4803 u8 8),Z692,Z692⟩,⟨(R u29 Z1506 29),Z6046,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R Z7453 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3854,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z962,(R (R Z5053 u56 56) u120 120),Z962,Z962⟩,⟨Z1760,(R (R Z6321 u44 44) u80 80),Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R Z7761 u59 59),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,(R Z4192 u84 84),Z334,Z334⟩,⟨Z1160,(R Z5313 u84 84),Z1160,Z1160⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,(R u103 Z2833 103)⟩,⟨⟨Z511,(R (R Z4540 u56 56) u120 120),Z511,Z511⟩,⟨Z1344,(R (R Z5668 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2170,(R Z7188 u80 80),Z2170,Z2170⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z746,(R Z4867 u8 8),Z746,Z746⟩,⟨(R u29 Z1564 29),Z6118,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z7503,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z193 u84 84),(R Z3991 u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u52 Z1005 52),Z5103,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1821 52),Z6386,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u113 Z2553 113)⟩,⟨⟨Z392,(R Z4256 u84 84),Z392,Z392⟩,⟨Z1191,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1191,Z1191⟩,⟨(R u103 Z2015 103),(R Z6783 u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3037⟩,⟨⟨Z543,Z4691,Z543,Z543⟩,⟨(R (R Z1384 u28 28) u59 59),(R (R Z5739 u56 56) u120 120),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7285 u59 59),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z789,(R Z4921 u84 84),Z789,Z789⟩,⟨Z1604,Z6195,Z1604,Z1604⟩,⟨(R u109 Z2411 109),(R Z7536 u58 58),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z275,(R Z4047 u8 8),Z275,Z275⟩,⟨Z1111,(R (R Z5174 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1857,Z6462,Z1857,Z1857⟩,(R u113 Z2615 113)⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5499 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6918,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z564,(R Z4744 u8 8),Z564,Z564⟩,⟨Z1411,(R (R Z5843 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2238,(R Z7355 u44 44),Z2238,Z2238⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4968,Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6278,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,(R Z7653 u44 44),Z2472,Z2472⟩⟩,⟨⟨Z296,Z4124,Z296,Z296⟩,⟨Z1137,Z5249,Z1137,Z1137⟩,⟨Z1931,Z6538,Z1931,Z1931⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z491,Z4447,Z491,Z491⟩,⟨(R u93 Z1286 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z7053 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3317⟩,⟨⟨Z605,(R Z4769 u8 8),Z605,Z605⟩,⟨(R u29 Z1483 29),Z5978,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),(R (R Z7412 u28 28) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z696,(R Z4827 u8 8),Z696,Z696⟩,⟨(R u93 Z1529 93),Z6062,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),(R (R Z7466 u59 59) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R Z984 u84 84),Z5064,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,(R Z6334 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z7810 u59 59),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4211,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1169,(R Z5330 u84 84),Z1169,Z1169⟩,⟨Z1973,(R Z6638 u44 44),Z1973,Z1973⟩,(R u113 Z2921 113)⟩,⟨⟨Z518,Z4567,Z518,Z518⟩,⟨Z1348,Z5692,Z1348,Z1348⟩,⟨Z2176,Z7202,Z2176,Z2176⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z767,(R (R (R Z4894 u8 8) u56 56) u120 120),Z767,Z767⟩,⟨(R u29 Z1568 29),Z6131,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7512 u28 28),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4008 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u52 Z1828 52),(R Z6406 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u113 Z2557 113)⟩,⟨⟨Z402,(R Z4275 u84 84),Z402,Z402⟩,⟨Z1195,Z5419,Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z6798,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3044⟩,⟨⟨Z547,(R (R Z4696 u56 56) u120 120),Z547,Z547⟩,⟨Z1390,(R (R Z5757 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2218,(R (R Z7305 u59 59) u80 80),Z2218,Z2218⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z798 u8 8),Z4931,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1637,Z6214,Z1637,Z1637⟩,⟨(R u109 Z2421 109),Z7542,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z4056,Z282,Z282⟩,⟨Z1117,(R (R Z5189 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1867 u116 116),(R Z6482 u58 58),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u60 (R u52 Z2637 52) 60)⟩,⟨⟨Z466,Z4351,Z466,Z466⟩,⟨Z1230,Z5521,Z1230,Z1230⟩,⟨(R u103 Z2058 103),(R (R Z6944 u59 59) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3211⟩,⟨⟨Z570,(R (R Z4752 u8 8) u84 84),Z570,Z570⟩,⟨Z1445,(R (R Z5859 u56 56) u120 120),Z1445,Z1445⟩,⟨Z2269,(R Z7398 u80 80),Z2269,Z2269⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4997,Z927,Z927⟩,⟨Z1712,(R Z6298 u80 80),Z1712,Z1712⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7690 u28 28) u44 44),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z300,Z4143,Z300,Z300⟩,⟨Z1142,Z5263,Z1142,Z1142⟩,⟨Z1940,(R Z6543 u44 44),Z1940,Z1940⟩,(R u126 Z2777 126)⟩,⟨⟨Z498,Z4471,Z498,Z498⟩,⟨Z1304,Z5603,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z7083,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3321⟩,⟨⟨(R Z612 u80 80),(R Z4775 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5990,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R (R Z7421 u59 59) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),(R Z4837 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6082,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2331 45),(R (R (R Z7486 u58 58) u59 59) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,(R Z3975 u8 8),Z180,Z180⟩,⟨Z990,Z5072,Z990,Z990⟩,⟨(R u103 Z1798 103),Z6351,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2521 113)⟩,⟨⟨Z347,Z4220,Z347,Z347⟩,⟨Z1177,(R Z5353 u84 84),Z1177,Z1177⟩,⟨(R u103 Z2004 103),(R Z6681 u59 59),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z528,(R (R Z4607 u56 56) u120 120),Z528,Z528⟩,⟨Z1355,Z5701,Z1355,Z1355⟩,⟨Z2182,Z7206,Z2182,Z2182⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),(R Z4905 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z6150,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),(R Z7517 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,(R Z4016 u8 8),Z244,Z244⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u52 Z1837 52),(R Z6422 u44 44),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 (R u49 Z2578 49) 52)⟩,⟨⟨Z406,(R (R (R Z4298 u56 56) u84 84) u120 120),Z406,Z406⟩,⟨Z1199,Z5455,Z1199,Z1199⟩,⟨(R u103 Z2026 103),(R Z6829 u28 28),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z3048 u124 124)⟩,⟨⟨Z555,(R (R Z4720 u56 56) u120 120),Z555,Z555⟩,⟨Z1395,(R (R Z5785 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2223,Z7310,Z2223,Z2223⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4938 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6238,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2435,(R Z7559 u59 59),Z2435,Z2435⟩⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,⟨Z1124,(R Z5199 u84 84),Z1124,Z1124⟩,⟨(R Z1894 u39 39),(R Z6502 u28 28),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z475,Z4367,Z475,Z475⟩,⟨(R (R Z1250 u84 84) u120 120),Z5537,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2065 103),Z6950,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4757 u8 8),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5935,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2275,(R Z7402 u80 80),Z2275,Z2275⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z932 u84 84),(R (R Z5008 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,(R (R Z6307 u28 28) u80 80),Z1733,Z1733⟩,⟨(R u49 Z2493 49),Z7733,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4156,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1146,(R (R Z5273 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1948,(R Z6562 u59 59),Z1948,Z1948⟩,Z2787⟩,⟨⟨Z502,Z4511,Z502,Z502⟩,⟨(R (R Z1329 u28 28) u58 58),Z5633,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R (R Z2157 u44 44) u58 58),Z7087,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4785 u8 8) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z6010,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R (R Z7432 u59 59) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4793 u8 8) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z6034,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R Z7444 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z161,Z3830,Z161,Z161⟩,⟨Z958,Z5042,Z958,Z958⟩,⟨Z1755,(R Z6314 u80 80),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z7749 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z331,(R (R Z4176 u56 56) u120 120),Z331,Z331⟩,⟨Z1154,Z5302,Z1154,Z1154⟩,⟨Z1961,(R Z6590 u58 58),Z1961,Z1961⟩,Z2828⟩,⟨⟨Z508,Z4535,Z508,Z508⟩,⟨Z1337,(R (R Z5649 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2164,(R Z7138 u44 44),Z2164,Z2164⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z731,(R Z4861 u8 8),Z731,Z731⟩,⟨(R u29 Z1554 29),Z6106,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z7494 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3986 u8 8) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 Z999 52),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1815,Z6370,Z1815,Z1815⟩,(R u49 Z2528 49)⟩,⟨⟨Z386,(R (R Z4240 u56 56) u120 120),Z386,Z386⟩,⟨Z1184,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1184,Z1184⟩,⟨(R u103 Z2010 103),(R Z6779 u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u126 Z2990 126)⟩,⟨⟨Z536,(R (R Z4659 u56 56) u120 120),Z536,Z536⟩,⟨(R Z1381 u28 28),(R (R Z5721 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2189,(R Z7250 u44 44),Z2189,Z2189⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z783,Z4915,Z783,Z783⟩,⟨(R u93 Z1593 93),Z6182,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z7531,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1101,(R (R Z5161 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1851,(R Z6450 u28 28),Z1851,Z1851⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z446 65),Z4315,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1206,(R (R Z5477 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2041,(R Z6876 u59 59),Z2041,Z2041⟩,(R u126 Z3201 126)⟩,⟨⟨Z561,(R Z4737 u8 8),Z561,Z561⟩,⟨Z1408,(R (R Z5813 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2235,(R Z7317 u58 58),Z2235,Z2235⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z894,Z4953,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6258,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2455 64),(R Z7625 u59 59),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z293,(R (R Z4107 u56 56) u120 120),Z293,Z293⟩,⟨Z1133,Z5224,Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6534,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2731 u125 125)⟩,⟨⟨Z486,(R (R Z4406 u56 56) u120 120),Z486,Z486⟩,⟨(R u29 Z1255 29),Z5567,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z7001,Z2083,Z2083⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z599,(R (R (R Z4764 u8 8) u56 56) u120 120),Z599,Z599⟩,⟨(R u29 Z1473 29),Z5966,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2289 u124 124),(R (R Z7408 u58 58) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z693,(R Z4804 u8 8),Z693,Z693⟩,⟨(R u29 Z1508 29),Z6050,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R (R Z7454 u44 44) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z979,(R Z5057 u84 84),Z979,Z979⟩,⟨Z1761,(R (R Z6322 u44 44) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z7769 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4198,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1164,(R Z5317 u84 84),Z1164,Z1164⟩,⟨Z1969,Z6614,Z1969,Z1969⟩,(R Z2835 u120 120)⟩,⟨⟨Z512,Z4551,Z512,Z512⟩,⟨Z1345,Z5671,Z1345,Z1345⟩,⟨Z2173,(R (R Z7191 u28 28) u80 80),Z2173,Z2173⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z747,(R (R (R Z4872 u8 8) u56 56) u120 120),Z747,Z747⟩,⟨(R u29 Z1565 29),Z6122,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z7504,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z194,(R Z3994 u8 8),Z194,Z194⟩,⟨(R u52 Z1008 52),(R (R Z5111 u56 56) u120 120),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1822,(R Z6390 u58 58),Z1822,Z1822⟩,(R u113 Z2554 113)⟩,⟨⟨Z395,(R Z4258 u84 84),Z395,Z395⟩,⟨Z1192,(R Z5411 u84 84),Z1192,Z1192⟩,⟨(R u103 Z2016 103),(R Z6784 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3038⟩,⟨⟨Z544,(R (R Z4693 u56 56) u120 120),Z544,Z544⟩,⟨(R (R Z1385 u28 28) u59 59),(R (R Z5743 u56 56) u120 120),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z7293 u80 80),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z790,Z4926,Z790,Z790⟩,⟨Z1606,Z6198,Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R Z7537 u59 59),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z276,Z4050,Z276,Z276⟩,⟨Z1112,(R (R Z5179 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1859,(R Z6466 u44 44),Z1859,Z1859⟩,(R u113 Z2616 113)⟩,⟨⟨Z460,Z4336,Z460,Z460⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5505 u56 56) u120 120),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z6932 u80 80),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z565,(R Z4746 u8 8),Z565,Z565⟩,⟨Z1412,Z5846,Z1412,Z1412⟩,⟨Z2239,(R Z7363 u44 44),Z2239,Z2239⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z907,(R (R Z4975 u56 56) u120 120),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6286 u59 59),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),(R (R Z7671 u44 44) u59 59),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z297,(R Z4126 u84 84),Z297,Z297⟩,⟨Z1138,Z5253,Z1138,Z1138⟩,⟨Z1935,Z6539,Z1935,Z1935⟩,(R Z2757 u56 56)⟩,⟨⟨Z492,Z4451,Z492,Z492⟩,⟨(R u93 Z1287 93),Z5580,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z7070 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3318⟩,⟨⟨Z606,(R Z4770 u8 8),Z606,Z606⟩,⟨(R u93 Z1484 93),Z5982,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),(R Z7415 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z715,(R Z4831 u8 8),Z715,Z715⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6066,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7472 u44 44) u59 59) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z174,Z3881,Z174,Z174⟩,⟨(R Z985 u84 84),Z5067,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z6338 u58 58) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z7825 u44 44) u59 59),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z4213,Z343,Z343⟩,⟨Z1170,(R Z5331 u84 84),Z1170,Z1170⟩,⟨Z1974,(R (R Z6642 u44 44) u58 58),Z1974,Z1974⟩,(R u113 Z2927 113)⟩,⟨⟨Z519,(R (R Z4576 u56 56) u120 120),Z519,Z519⟩,⟨Z1349,Z5693,Z1349,Z1349⟩,⟨Z2177,Z7203,Z2177,Z2177⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R Z4897 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),Z6134,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),(R Z7513 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4010 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5137,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u52 Z1830 52),Z6410,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z403 u80 80),(R Z4276 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1196,(R (R Z5439 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u103 Z2023 103),(R Z6799 u44 44),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3045⟩,⟨⟨Z548,Z4707,Z548,Z548⟩,⟨Z1391,(R (R Z5770 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2219,Z7307,Z2219,Z2219⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,⟨(R Z799 u8 8),Z4932,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1643,Z6218,Z1643,Z1643⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7543 u58 58),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z284,(R Z4058 u84 84),Z284,Z284⟩,⟨Z1119,(R Z5193 u84 84),Z1119,Z1119⟩,⟨(R Z1868 u116 116),(R Z6486 u59 59),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u60 (R u52 Z2648 52) 60)⟩,⟨⟨Z469,(R (R Z4354 u56 56) u120 120),Z469,Z469⟩,⟨Z1235,Z5527,Z1235,Z1235⟩,⟨(R u103 Z2060 103),Z6946,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R Z3237 u59 59)⟩,⟨⟨Z576,(R Z4753 u8 8),Z576,Z576⟩,⟨Z1451,(R (R Z5865 u56 56) u120 120),Z1451,Z1451⟩,⟨Z2270,(R Z7399 u80 80),Z2270,Z2270⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z928,(R (R Z4998 u56 56) u120 120),Z928,Z928⟩,⟨Z1723,(R Z6299 u80 80),Z1723,Z1723⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7695 u28 28) u59 59),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z314,Z4146,Z314,Z314⟩,⟨Z1143,(R (R Z5264 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1943,Z6550,Z1943,Z1943⟩,(R u126 Z2778 126)⟩,⟨⟨Z499,Z4491,Z499,Z499⟩,⟨Z1307,(R (R Z5604 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2133,(R Z7084 u28 28),Z2133,Z2133⟩,Z3325⟩,⟨⟨(R Z613 u80 80),(R Z4779 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z5994,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R (R Z7423 u28 28) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),(R (R (R Z4845 u8 8) u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z6086,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),(R Z7490 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,(R Z3979 u8 8),Z182,Z182⟩,⟨Z992,(R Z5073 u84 84),Z992,Z992⟩,⟨Z1799,Z6354,Z1799,Z1799⟩,Z2522⟩,⟨⟨Z380,Z4227,Z380,Z380⟩,⟨Z1178,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1178,Z1178⟩,⟨(R u103 Z2006 103),(R Z6682 u59 59),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z529,(R (R Z4608 u56 56) u120 120),Z529,Z529⟩,⟨Z1356,(R (R Z5704 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2183,Z7207,Z2183,Z2183⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,Z4906,Z776,Z776⟩,⟨(R u93 Z1583 93),Z6154,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),(R (R Z7520 u28 28) u59 59),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,(R Z4023 u8 8),Z247,Z247⟩,⟨(R u93 Z1083 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6430,Z1845,Z1845⟩,(R u52 (R u49 Z2579 49) 52)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,(R (R Z5460 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2027 103),(R Z6830 u28 28),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z556,(R Z4733 u8 8),Z556,Z556⟩,⟨Z1396,(R (R Z5798 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2224,Z7311,Z2224,Z2224⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4942 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6242,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u64 Z2443 64),(R Z7571 u44 44),(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,⟨Z1125,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6506 u28 28) u44 44),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z477,Z4379,Z477,Z477⟩,⟨(R Z1251 u120 120),(R (R Z5538 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2069,Z6951,Z2069,Z2069⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4758 u8 8),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5939,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2277,(R Z7403 u80 80),Z2277,Z2277⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z933 u84 84),Z5011,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,(R Z6309 u80 80),Z1735,Z1735⟩,⟨(R u49 Z2505 49),(R Z7734 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4163,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1147,(R (R Z5281 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1949,Z6570,Z1949,Z1949⟩,Z2802⟩,⟨⟨Z503,Z4519,Z503,Z503⟩,⟨(R (R Z1330 u28 28) u58 58),(R (R Z5634 u56 56) u120 120),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨(R Z2158 u44 44),(R Z7088 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4788 u8 8) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z6014,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),(R (R Z7434 u28 28) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,(R (R Z4794 u8 8) u84 84),Z671,Z671⟩,⟨(R u29 Z1503 29),Z6038,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R (R Z7446 u44 44) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3840,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z959,(R (R Z5043 u56 56) u120 120),Z959,Z959⟩,⟨Z1756,(R Z6315 u80 80),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z7750 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z332,Z4187,Z332,Z332⟩,⟨Z1155,(R (R Z5303 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1962,(R Z6594 u59 59),Z1962,Z1962⟩,(R u103 Z2830 103)⟩,⟨⟨Z509,(R (R Z4538 u56 56) u120 120),Z509,Z509⟩,⟨Z1342,Z5658,Z1342,Z1342⟩,⟨Z2165,(R Z7165 u59 59),Z2165,Z2165⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z732,(R Z4863 u8 8),Z732,Z732⟩,⟨(R u29 Z1555 29),(R Z6110 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z7496,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z3988 u8 8) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1001,Z5093,Z1001,Z1001⟩,⟨Z1818,(R Z6374 u44 44),Z1818,Z1818⟩,(R u49 Z2529 49)⟩,⟨⟨Z389,Z4251,Z389,Z389⟩,⟨Z1187,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R u103 Z2011 103),(R Z6780 u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u126 Z2991 126)⟩,⟨⟨Z539,Z4671,Z539,Z539⟩,⟨(R (R Z1382 u28 28) u59 59),(R (R Z5734 u56 56) u120 120),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z7258 u44 44),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z784,Z4916,Z784,Z784⟩,⟨(R u93 Z1594 93),Z6186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),(R Z7532 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4035 u8 8) u56 56) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1107,Z5164,Z1107,Z1107⟩,⟨Z1853,Z6454,Z1853,Z1853⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z447 65),Z4316,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,(R (R Z5490 u56 56) u120 120),Z1212,Z1212⟩,⟨(R (R Z2051 u39 39) u56 56),Z6887,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u126 Z3202 126)⟩,⟨⟨Z562,(R Z4738 u8 8),Z562,Z562⟩,⟨Z1409,Z5838,Z1409,Z1409⟩,⟨Z2236,(R Z7325 u44 44),Z2236,Z2236⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z897,Z4957,Z897,Z897⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2457 u44 44),(R Z7633 u28 28),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z294,Z4119,Z294,Z294⟩,⟨Z1134,(R (R Z5231 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1924,Z6535,Z1924,Z1924⟩,Z2734⟩,⟨⟨Z488,(R (R Z4408 u56 56) u120 120),Z488,Z488⟩,⟨(R u29 Z1267 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),(R Z7002 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z600,(R Z4767 u8 8),Z600,Z600⟩,⟨(R u29 Z1476 29),(R Z5970 u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2290,(R (R Z7409 u59 59) u80 80),Z2290,Z2290⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z694,(R (R (R Z4809 u8 8) u56 56) u120 120),Z694,Z694⟩,⟨(R u93 Z1527 93),Z6054,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R (R Z7459 u59 59) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3866,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z980,Z5061,Z980,Z980⟩,⟨Z1762,(R (R Z6323 u44 44) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R Z7789 u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4207,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1165,(R Z5318 u84 84),Z1165,Z1165⟩,⟨Z1971,(R Z6622 u59 59),Z1971,Z1971⟩,Z2893⟩,⟨⟨Z513,Z4554,Z513,Z513⟩,⟨Z1346,(R (R Z5676 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2174,(R Z7192 u80 80),Z2174,Z2174⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z748,(R (R (R Z4885 u8 8) u56 56) u120 120),Z748,Z748⟩,⟨(R u29 Z1566 29),(R Z6126 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7505 u44 44),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3996 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1010 u28 28),Z5122,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u52 Z1824 52),(R Z6394 u59 59),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u113 Z2555 113)⟩,⟨⟨Z398,(R Z4272 u84 84),Z398,Z398⟩,⟨Z1193,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨(R u103 Z2020 103),(R (R Z6791 u59 59) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z3042⟩,⟨⟨Z545,(R (R Z4694 u56 56) u120 120),Z545,Z545⟩,⟨Z1388,Z5746,Z1388,Z1388⟩,⟨(R Z2215 u59 59),(R (R Z7296 u28 28) u80 80),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z793,Z4927,Z793,Z793⟩,⟨(R u64 Z1626 64),Z6202,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7539 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z277,Z4052,Z277,Z277⟩,⟨Z1114,(R (R Z5183 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1862,Z6474,Z1862,Z1862⟩,(R u113 Z2617 113)⟩,⟨⟨Z462,Z4343,Z462,Z462⟩,⟨(R (R Z1227 u8 8) u56 56),Z5512,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6934 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z566,(R (R (R Z4747 u8 8) u56 56) u120 120),Z566,Z566⟩,⟨Z1440,(R (R Z5849 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2240,(R (R Z7381 u44 44) u59 59),Z2240,Z2240⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,(R (R Z4987 u56 56) u120 120),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6294 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7680 u59 59),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z298,(R Z4128 u84 84),Z298,Z298⟩,⟨Z1139,(R (R Z5254 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1936,(R Z6541 u44 44),Z1936,Z1936⟩,(R u126 Z2768 126)⟩,⟨⟨Z496,(R (R Z4455 u56 56) u120 120),Z496,Z496⟩,⟨(R u93 Z1292 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R (R Z7080 u59 59) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3319⟩,⟨⟨Z607,(R Z4773 u8 8),Z607,Z607⟩,⟨(R u93 Z1485 93),(R Z5986 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u124 124),(R (R Z7416 u44 44) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R Z4833 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),Z6070,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z7481 u59 59) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z176,Z3882,Z176,Z176⟩,⟨(R Z986 u84 84),Z5068,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R (R Z6342 u59 59) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R Z7844 u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4215,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1172,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1172,Z1172⟩,⟨Z1975,Z6674,Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨Z522,Z4595,Z522,Z522⟩,⟨Z1353,(R (R Z5694 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2178,(R Z7204 u28 28),Z2178,Z2178⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R (R (R Z4900 u8 8) u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z6138,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7514 u28 28),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4012 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5138,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6414,Z1831,Z1831⟩,Z2575⟩,⟨⟨(R Z404 u80 80),(R Z4278 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1197,(R (R Z5450 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2024 103),(R Z6807 u28 28),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3046 u124 124)⟩,⟨⟨Z550,(R (R Z4718 u56 56) u120 120),Z550,Z550⟩,⟨Z1393,(R (R Z5775 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2220,Z7308,Z2220,Z2220⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4933 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1653 u80 80),(R Z6234 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7544 u59 59),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z285,(R Z4060 u84 84),Z285,Z285⟩,⟨Z1121,(R Z5194 u84 84),Z1121,Z1121⟩,⟨(R Z1869 u116 116),(R Z6494 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R u52 Z2651 52) u56 56)⟩,⟨⟨Z471,(R (R Z4355 u56 56) u120 120),Z471,Z471⟩,⟨Z1241,(R (R Z5528 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u103 Z2061 103),(R Z6948 u28 28),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3255⟩,⟨⟨(R Z586 u28 28),(R Z4754 u8 8),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5907,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2272,(R (R Z7400 u28 28) u80 80),Z2272,Z2272⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z930 u84 84),Z5003,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1729,(R Z6302 u80 80),Z1729,Z1729⟩,⟨(R u49 Z2490 49),(R (R (R Z7716 u28 28) u44 44) u59 59),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z317,Z4147,Z317,Z317⟩,⟨Z1144,Z5267,Z1144,Z1144⟩,⟨Z1945,Z6554,Z1945,Z1945⟩,(R u126 Z2780 126)⟩,⟨⟨Z500,Z4495,Z500,Z500⟩,⟨Z1315,(R (R Z5613 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2136,Z7085,Z2136,Z2136⟩,Z3327⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4780 u8 8) u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),Z5998,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R (R Z7427 u44 44) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z722,(R Z4854 u8 8),Z722,Z722⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6090 u58 58),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2334 45),Z7491,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,(R Z3980 u8 8),Z185,Z185⟩,⟨(R u52 Z993 52),(R Z5074 u84 84),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1800,(R Z6358 u28 28),Z1800,Z1800⟩,(R u52 (R u49 Z2523 49) 52)⟩,⟨⟨Z382,Z4231,Z382,Z382⟩,⟨Z1179,(R Z5373 u84 84),Z1179,Z1179⟩,⟨(R u103 Z2007 103),(R Z6683 u59 59),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u126 Z2978 126)⟩,⟨⟨Z531,Z4619,Z531,Z531⟩,⟨Z1358,Z5712,Z1358,Z1358⟩,⟨Z2184,(R Z7208 u44 44),Z2184,Z2184⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z778,Z4910,Z778,Z778⟩,⟨(R u93 Z1590 93),(R Z6162 u59 59),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z7522,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,(R Z4027 u8 8),Z255,Z255⟩,⟨Z1091,Z5147,Z1091,Z1091⟩,⟨Z1846,Z6434,Z1846,Z1846⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z434 65),(R Z4311 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z5464,Z1201,Z1201⟩,⟨(R u103 Z2028 103),(R (R Z6837 u28 28) u59 59),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z3050 u124 124)⟩,⟨⟨Z557,(R Z4734 u8 8),Z557,Z557⟩,⟨Z1402,Z5801,Z1402,Z1402⟩,⟨Z2225,Z7312,Z2225,Z2225⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4943 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6246,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2444,(R (R Z7586 u28 28) u59 59),Z2444,Z2444⟩⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,⟨Z1128,Z5208,Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R Z6514 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z478,Z4382,Z478,Z478⟩,⟨(R (R Z1252 u84 84) u120 120),Z5541,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2071,(R Z6952 u44 44),Z2071,Z2071⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z593,(R Z4759 u8 8),Z593,Z593⟩,⟨(R (R Z1465 u84 84) u124 124),Z5954,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2281,(R (R Z7404 u44 44) u80 80),Z2281,Z2281⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,(R (R Z5017 u56 56) u120 120),Z934,Z934⟩,⟨Z1736,(R Z6310 u80 80),Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R Z7738 u58 58),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4170,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1148,(R (R Z5294 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1951,(R Z6574 u44 44),Z1951,Z1951⟩,Z2805⟩,⟨⟨Z504,Z4520,Z504,Z504⟩,⟨(R (R Z1333 u28 28) u58 58),Z5638,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨(R (R Z2159 u44 44) u58 58),Z7090,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4789 u8 8) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R Z6018 u58 58),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R (R Z7436 u28 28) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29574 ok29574)
